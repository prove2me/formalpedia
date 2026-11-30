-- Prove2me | solution 1 for ForestPersuasion.Symmetric.recursion_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:34:25.980385+00:00
-- url     : https://prove2.me/submissions/d8a38eb7-4e93-4f4c-8f1f-12fa553e44af

import Definitions.hex_a6.hex_27.Def_ForestPersuasion_Symmetric_DP

open scoped NNReal ENNReal
open Classical

namespace ForestPersuasion.Symmetric.R7Aux

noncomputable section

/-! ## Generic lemmas -/

theorem iInf2_attain {α β : Type*} [Finite α] [CompleteLinearOrder β] (P : α → Prop)
    (f : α → β) :
    (∃ a, P a ∧ (⨅ a, ⨅ (_ : P a), f a) = f a) ∨ (⨅ a, ⨅ (_ : P a), f a) = ⊤ := by
  by_cases h : ∃ a, P a
  · left
    have hne : Nonempty {a // P a} := ⟨⟨h.choose, h.choose_spec⟩⟩
    obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite (f := fun a : {a // P a} => f a.val)
    refine ⟨a.val, a.property, ?_⟩
    rw [iInf_subtype']
    exact ha.symm
  · right
    push Not at h
    simp [h]

theorem sum_coe_ereal {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem sum_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal) (h : ∀ i ∈ s, f i ≠ ⊥) :
    ∑ i ∈ s, f i ≠ ⊥ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr ⟨h a (Finset.mem_insert_self _ _),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))⟩

theorem sum_eq_top {ι : Type*} (s : Finset ι) (f : ι → EReal) (h : ∀ i ∈ s, f i ≠ ⊥)
    (ht : ∃ i ∈ s, f i = ⊤) : ∑ i ∈ s, f i = ⊤ := by
  induction s using Finset.induction_on with
  | empty => simp at ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨i, hi, hti⟩ := ht
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · rw [hti]
      exact EReal.top_add_of_ne_bot (sum_ne_bot s f (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    · rw [ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) ⟨i, hi', hti⟩]
      exact EReal.add_top_of_ne_bot (h a (Finset.mem_insert_self _ _))

/-! ## Forest facts -/

section Forest

variable {n : ℕ} (G : Hierarchy n)

theorem mem_desc {j r : Fin n} : r ∈ G.descendants j ↔ Relation.ReflTransGen G.Edge j r := by
  simp [Hierarchy.descendants]

theorem self_mem_desc (j : Fin n) : j ∈ G.descendants j := (mem_desc G).2 .refl

theorem mem_children {j i : Fin n} : i ∈ G.children j ↔ G.Edge j i := by
  simp [Hierarchy.children]

theorem desc_subset {i j : Fin n} (h : i ∈ G.descendants j) : G.descendants i ⊆ G.descendants j :=
  fun r hr => (mem_desc G).2 (((mem_desc G).1 h).trans ((mem_desc G).1 hr))

theorem child_mem_desc {i j : Fin n} (h : i ∈ G.children j) : i ∈ G.descendants j :=
  (mem_desc G).2 (.single ((mem_children G).1 h))

theorem no_cycle (hG : G.Valid) {i j : Fin n} (h1 : Relation.ReflTransGen G.Edge i j)
    (h2 : G.Edge j i) : False := by
  have h3 : Relation.TransGen G.Edge j j := Relation.TransGen.head' h2 h1
  exact (hG.transGen).irrefl.irrefl j h3

theorem comparable {a b r : Fin n} (ha : Relation.ReflTransGen G.Edge a r)
    (hb : Relation.ReflTransGen G.Edge b r) :
    Relation.ReflTransGen G.Edge a b ∨ Relation.ReflTransGen G.Edge b a := by
  induction ha generalizing b with
  | refl => exact Or.inr hb
  | tail hab hmr ih =>
    rename_i m r'
    rcases Relation.ReflTransGen.cases_tail hb with h | ⟨m', hbm', hm'r⟩
    · exact Or.inl (h ▸ hab.tail hmr)
    · have : m' = m := by
        unfold Hierarchy.Edge at hmr hm'r
        rw [hmr] at hm'r
        exact (Option.some.inj hm'r).symm
      subst this
      exact ih hbm'

theorem not_mem_desc_child (hG : G.Valid) {i j : Fin n} (hi : i ∈ G.children j) :
    j ∉ G.descendants i := fun h =>
  no_cycle G hG ((mem_desc G).1 h) ((mem_children G).1 hi)

theorem desc_disjoint (hG : G.Valid) {i i' j : Fin n} (hi : i ∈ G.children j)
    (hi' : i' ∈ G.children j) (hne : i ≠ i') :
    Disjoint (G.descendants i) (G.descendants i') := by
  rw [Finset.disjoint_left]
  intro r hr hr'
  have key : ∀ {a b : Fin n}, a ∈ G.children j → b ∈ G.children j → a ≠ b →
      Relation.ReflTransGen G.Edge a b → False := by
    intro a b ha hb hab h
    rcases Relation.ReflTransGen.cases_tail h with h' | ⟨p, hap, hpb⟩
    · exact hab h'.symm
    · have : p = j := by
        have e1 := (mem_children G).1 hb
        unfold Hierarchy.Edge at e1 hpb
        rw [e1] at hpb
        exact (Option.some.inj hpb).symm
      subst this
      exact no_cycle G hG hap ((mem_children G).1 ha)
  rcases comparable G ((mem_desc G).1 hr) ((mem_desc G).1 hr') with h | h
  · exact key hi hi' hne h
  · exact key hi' hi (Ne.symm hne) h

theorem desc_eq (hG : G.Valid) (j : Fin n) :
    G.descendants j = insert j ((G.children j).biUnion G.descendants) := by
  ext r
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head ((mem_desc G).1 h) with h' | ⟨c, hjc, hcr⟩
    · exact Or.inl h'.symm
    · exact Or.inr ⟨c, (mem_children G).2 hjc, (mem_desc G).2 hcr⟩
  · rintro (rfl | ⟨c, hc, hr⟩)
    · exact self_mem_desc G _
    · exact desc_subset G (child_mem_desc G hc) hr

theorem sum_desc {M : Type*} [AddCommMonoid M] (hG : G.Valid) (j : Fin n) (g : Fin n → M) :
    ∑ r ∈ G.descendants j, g r = g j + ∑ i ∈ G.children j, ∑ r ∈ G.descendants i, g r := by
  rw [desc_eq G hG j, Finset.sum_insert, Finset.sum_biUnion]
  · intro i hi i' hi' hne
    exact desc_disjoint G hG hi hi' hne
  · simp only [Finset.mem_biUnion, not_exists, not_and]
    intro i hi hj
    exact not_mem_desc_child G hG hi hj

theorem sum_desc_erase {M : Type*} [AddCommMonoid M] (hG : G.Valid) (j : Fin n)
    (g : Fin n → M) :
    ∑ r ∈ (G.descendants j).erase j, g r = ∑ i ∈ G.children j, ∑ r ∈ G.descendants i, g r := by
  rw [desc_eq G hG j, Finset.erase_insert, Finset.sum_biUnion]
  · intro i hi i' hi' hne
    exact desc_disjoint G hG hi hi' hne
  · simp only [Finset.mem_biUnion, not_exists, not_and]
    intro i hi hj
    exact not_mem_desc_child G hG hi hj

theorem parent_of_mem {j r : Fin n} (hr : r ∈ G.descendants j) (hne : r ≠ j) :
    ∃ p, G.parent r = some p ∧ p ∈ G.descendants j := by
  rcases Relation.ReflTransGen.cases_tail ((mem_desc G).1 hr) with h | ⟨p, hjp, hpr⟩
  · exact absurd h hne
  · exact ⟨p, hpr, (mem_desc G).2 hjp⟩

theorem parent_not_mem (hG : G.Valid) {j p : Fin n} (hp : G.parent j = some p) :
    p ∉ G.descendants j := fun h => no_cycle G hG ((mem_desc G).1 h) hp

end Forest


/-! ## Costs on total grid assignments -/

section Cost

variable {n : ℕ} (I : Model n) (C : DualCoefficients I)

/-- Adopter count among strict descendants of `i`. -/
def Kt (V : Fin n → Grid I) (i : Fin n) : ℕ :=
  (((I.hierarchy.descendants i).erase i).filter (fun r => threshold I r ≤ (V r).val)).card

def nodeT (V : Fin n → Grid I) (r : Fin n) : ℝ :=
  (1 - (V r).val) * C.gamma r (Kt I V r) (V r)

def edgeT (V : Fin n → Grid I) (b : Fin n) : ℝ :=
  match I.hierarchy.parent b with
  | none => 0
  | some p => ((V p).val - (V b).val) * C.delta (p, b) (Kt I V b) (V b)

def cost (j : Fin n) (V : Fin n → Grid I) : ℝ :=
  (∑ r ∈ I.hierarchy.descendants j, nodeT I C V r) +
    ∑ b ∈ (I.hierarchy.descendants j).erase j, edgeT I C V b

theorem Kt_decomp (hG : I.hierarchy.Valid) (j : Fin n) (V : Fin n → Grid I) :
    Kt I V j = ∑ i ∈ I.hierarchy.children j,
      (Kt I V i + if threshold I i ≤ (V i).val then 1 else 0) := by
  unfold Kt
  rw [Finset.card_filter, sum_desc_erase _ hG]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.card_filter, ← Finset.add_sum_erase _ _ (self_mem_desc _ i), add_comm]

theorem cost_decomp (hG : I.hierarchy.Valid) (j : Fin n) (V : Fin n → Grid I) :
    cost I C j V = nodeT I C V j + ∑ i ∈ I.hierarchy.children j,
      (((V j).val - (V i).val) * C.delta (j, i) (Kt I V i) (V i) + cost I C i V) := by
  unfold cost
  rw [sum_desc _ hG, sum_desc_erase _ hG]
  have he : ∀ i ∈ I.hierarchy.children j,
      ∑ b ∈ I.hierarchy.descendants i, edgeT I C V b =
        ((V j).val - (V i).val) * C.delta (j, i) (Kt I V i) (V i) +
          ∑ b ∈ (I.hierarchy.descendants i).erase i, edgeT I C V b := by
    intro i hi
    rw [← Finset.add_sum_erase _ _ (self_mem_desc _ i)]
    have hp : I.hierarchy.parent i = some j := (mem_children _).1 hi
    simp [edgeT, hp]
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_add_distrib]
  ring

theorem Kt_congr {V V' : Fin n → Grid I} {i : Fin n}
    (h : ∀ r ∈ I.hierarchy.descendants i, V r = V' r) : Kt I V i = Kt I V' i := by
  unfold Kt
  congr 1
  apply Finset.filter_congr
  intro r hr
  rw [h r (Finset.mem_of_mem_erase hr)]

theorem cost_congr {V V' : Fin n → Grid I} {i : Fin n}
    (h : ∀ r ∈ I.hierarchy.descendants i, V r = V' r) : cost I C i V = cost I C i V' := by
  unfold cost
  congr 1
  · apply Finset.sum_congr rfl
    intro r hr
    have hK : Kt I V r = Kt I V' r :=
      Kt_congr I (fun r' hr' => h r' (desc_subset _ hr hr'))
    simp [nodeT, hK, h r hr]
  · apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨p, hp, hpm⟩ := parent_of_mem _ (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
    have hK : Kt I V b = Kt I V' b :=
      Kt_congr I (fun r' hr' => h r' (desc_subset _ (Finset.mem_of_mem_erase hb) hr'))
    simp [edgeT, hp, hK, h p hpm, h b (Finset.mem_of_mem_erase hb)]

/-! ### Link with the subtree definitions -/

theorem subtreeK_eq (j : Fin n) (v : SubtreeVector I j) (V : Fin n → Grid I)
    (hV : ∀ r (hr : r ∈ I.hierarchy.descendants j), V r = v ⟨r, hr⟩) {i : Fin n}
    (hi : i ∈ I.hierarchy.descendants j) : subtreeK I j v i = Kt I V i := by
  unfold subtreeK Kt
  rw [Finset.card_filter, Finset.card_filter]
  have h1 : ∀ r : {r // r ∈ I.hierarchy.descendants j},
      (if r.val ∈ I.hierarchy.descendants i ∧ r.val ≠ i ∧ threshold I r.val ≤ (v r).val then 1 else 0)
        = (fun r : Fin n => if r ∈ I.hierarchy.descendants i ∧ r ≠ i ∧
            threshold I r ≤ (V r).val then 1 else 0) r.val := by
    intro r
    simp only [hV r.val r.property]
  rw [Finset.sum_congr rfl (fun r _ => h1 r)]
  rw [Finset.sum_coe_sort (I.hierarchy.descendants j)
    (fun r : Fin n => if r ∈ I.hierarchy.descendants i ∧ r ≠ i ∧
            threshold I r ≤ (V r).val then 1 else 0)]
  rw [← Finset.card_filter, ← Finset.card_filter]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨⟨h2, h1⟩, h3⟩
  · rintro ⟨⟨h2, h1⟩, h3⟩
    exact ⟨desc_subset _ hi h1, h1, h2, h3⟩

theorem inner_edge_sum (j b : Fin n) (T : Fin n → ℝ) :
    (∑ a ∈ I.hierarchy.descendants j, if I.hierarchy.Edge a b then T a else 0) =
      match I.hierarchy.parent b with
      | none => 0
      | some p => if p ∈ I.hierarchy.descendants j then T p else 0 := by
  unfold Hierarchy.Edge
  cases hp : I.hierarchy.parent b with
  | none => simp
  | some p =>
    simp only [Option.some.injEq]
    exact Finset.sum_ite_eq _ _ _

theorem subtreeCost_eq (hG : I.hierarchy.Valid) (j : Fin n) (v : SubtreeVector I j)
    (V : Fin n → Grid I)
    (hV : ∀ r (hr : r ∈ I.hierarchy.descendants j), V r = v ⟨r, hr⟩) :
    subtreeCost I C j v = cost I C j V := by
  unfold subtreeCost cost
  congr 1
  · rw [← Finset.sum_coe_sort (I.hierarchy.descendants j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [subtreeK_eq I j v V hV i.property, ← hV i.val i.property]
    rfl
  · rw [Finset.sum_comm]
    have h2 : ∀ b : {b // b ∈ I.hierarchy.descendants j},
        (∑ a : {a // a ∈ I.hierarchy.descendants j},
          if I.hierarchy.Edge a.val b.val then
            ((v a).val - (v b).val) * C.delta (a.val, b.val) (subtreeK I j v b.val) (v b) else 0) =
        (fun b : Fin n => ∑ a ∈ I.hierarchy.descendants j,
          if I.hierarchy.Edge a b then
            ((V a).val - (V b).val) * C.delta (a, b) (Kt I V b) (V b) else 0) b.val := by
      intro b
      dsimp only
      rw [← Finset.sum_coe_sort (I.hierarchy.descendants j)]
      apply Finset.sum_congr rfl
      intro a _
      rw [subtreeK_eq I j v V hV b.property, ← hV a.val a.property, ← hV b.val b.property]
    rw [Finset.sum_congr rfl (fun b _ => h2 b), Finset.sum_coe_sort (I.hierarchy.descendants j)
      (fun b : Fin n => ∑ a ∈ I.hierarchy.descendants j,
          if I.hierarchy.Edge a b then
            ((V a).val - (V b).val) * C.delta (a, b) (Kt I V b) (V b) else 0)]
    simp only [inner_edge_sum I j]
    rw [← Finset.add_sum_erase _ _ (self_mem_desc _ j)]
    have h0 : (match I.hierarchy.parent j with
      | none => (0 : ℝ)
      | some p => if p ∈ I.hierarchy.descendants j then
          ((V p).val - (V j).val) * C.delta (p, j) (Kt I V j) (V j) else 0) = 0 := by
      cases hp : I.hierarchy.parent j with
      | none => rfl
      | some p => simp [parent_not_mem _ hG hp]
    rw [h0, zero_add]
    apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨p, hp, hpm⟩ := parent_of_mem _ (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
    simp [edgeT, hp, hpm]

end Cost

/-! ## The minimization over total assignments -/

section Main

variable {n : ℕ} (I : Model n) (C : DualCoefficients I)

def gridZero : Grid I := ⟨0, Finset.mem_insert_self _ _⟩

theorem card_desc_pos (i : Fin n) : 0 < (I.hierarchy.descendants i).card :=
  Finset.card_pos.2 ⟨i, self_mem_desc _ i⟩

def dflt : (i : Fin n) → Fin (I.hierarchy.descendants i).card × Grid I :=
  fun i => (⟨0, card_desc_pos I i⟩, gridZero I)

theorem Kt_lt (V : Fin n → Grid I) (i : Fin n) : Kt I V i < (I.hierarchy.descendants i).card :=
  lt_of_le_of_lt (Finset.card_filter_le _ _) (Finset.card_erase_lt_of_mem (self_mem_desc _ i))

def Fv (j : Fin n) (κ : ℕ) (q : Grid I) : EReal :=
  ⨅ V : Fin n → Grid I, ⨅ (_ : V j = q ∧ Kt I V j = κ), (cost I C j V : EReal)

theorem F_eq (hG : I.hierarchy.Valid) (j : Fin n) (κ : ℕ) (q : Grid I) :
    F I C j κ q = Fv I C j κ q := by
  unfold F Fv
  apply le_antisymm
  · apply le_iInf₂
    rintro V ⟨h1, h2⟩
    refine iInf₂_le_of_le (fun r => V r.val) ⟨h1, ?_⟩ ?_
    · rw [subtreeK_eq I j _ V (fun r hr => rfl) (self_mem_desc _ j)]; exact h2
    · rw [subtreeCost_eq I C hG j _ V (fun r hr => rfl)]
  · apply le_iInf₂
    rintro v ⟨h1, h2⟩
    let V : Fin n → Grid I := fun r =>
      if h : r ∈ I.hierarchy.descendants j then v ⟨r, h⟩ else q
    have hV : ∀ r (hr : r ∈ I.hierarchy.descendants j), V r = v ⟨r, hr⟩ :=
      fun r hr => dif_pos hr
    refine iInf₂_le_of_le V ⟨?_, ?_⟩ ?_
    · rw [hV j (self_mem_desc _ j)]; exact h1
    · rw [← subtreeK_eq I j v V hV (self_mem_desc _ j)]; exact h2
    · rw [subtreeCost_eq I C hG j v V hV]

theorem Fv_cases (j : Fin n) (κ : ℕ) (q : Grid I) :
    (∃ V : Fin n → Grid I, (V j = q ∧ Kt I V j = κ) ∧ Fv I C j κ q = (cost I C j V : EReal)) ∨
      Fv I C j κ q = ⊤ :=
  iInf2_attain _ _

theorem F_ne_bot (hG : I.hierarchy.Valid) (j : Fin n) (κ : ℕ) (q : Grid I) :
    F I C j κ q ≠ ⊥ := by
  rw [F_eq I C hG]
  rcases Fv_cases I C j κ q with ⟨V, -, h⟩ | h
  · rw [h]; exact EReal.coe_ne_bot _
  · rw [h]; simp

theorem F_le_cost (hG : I.hierarchy.Valid) (i : Fin n) (V : Fin n → Grid I) :
    F I C i (Kt I V i) (V i) ≤ (cost I C i V : EReal) := by
  rw [F_eq I C hG]
  exact iInf₂_le V ⟨rfl, rfl⟩

/-- Recursion (7). -/
theorem rec_a (hG : I.hierarchy.Valid) (j : Fin n) (κ : ℕ) (q : Grid I) :
    F I C j κ q = (((1 - q.val) * C.gamma j κ q : ℝ) : EReal) + childrenMinimum I C j κ q := by
  apply le_antisymm
  · rcases iInf2_attain (fun c : ChildChoice I j => childCount I j c = κ)
        (fun c : ChildChoice I j => ∑ i : {i // i ∈ I.hierarchy.children j},
          (F I C i.val (c i).1.val (c i).2 +
            (((q.val - (c i).2.val) * C.delta (j, i.val) (c i).1.val (c i).2 : ℝ) : EReal)))
        with ⟨c, hc, hval⟩ | htop
    · have hcm : childrenMinimum I C j κ q = ∑ i : {i // i ∈ I.hierarchy.children j},
          (F I C i.val (c i).1.val (c i).2 +
            (((q.val - (c i).2.val) * C.delta (j, i.val) (c i).1.val (c i).2 : ℝ) : EReal)) := hval
      by_cases hfin : ∀ i : {i // i ∈ I.hierarchy.children j}, F I C i.val (c i).1.val (c i).2 ≠ ⊤
      · have hW : ∀ i : {i // i ∈ I.hierarchy.children j}, ∃ W : Fin n → Grid I,
            (W i.val = (c i).2 ∧ Kt I W i.val = (c i).1.val) ∧
              F I C i.val (c i).1.val (c i).2 = (cost I C i.val W : EReal) := by
          intro i
          rcases Fv_cases I C i.val (c i).1.val (c i).2 with ⟨W, hW1, hW2⟩ | h
          · exact ⟨W, hW1, by rw [F_eq I C hG]; exact hW2⟩
          · exact absurd (by rw [F_eq I C hG]; exact h) (hfin i)
        choose W hW using hW
        let V : Fin n → Grid I := fun r =>
          if r = j then q else
            if h : ∃ i : {i // i ∈ I.hierarchy.children j}, r ∈ I.hierarchy.descendants i.val
            then W (Classical.choose h) r else q
        have hVW : ∀ (i : {i // i ∈ I.hierarchy.children j}) (r : Fin n),
            r ∈ I.hierarchy.descendants i.val → V r = W i r := by
          intro i r hr
          have hrj : r ≠ j := by
            rintro rfl
            exact not_mem_desc_child _ hG i.property hr
          have hex : ∃ i : {i // i ∈ I.hierarchy.children j}, r ∈ I.hierarchy.descendants i.val :=
            ⟨i, hr⟩
          have hch : Classical.choose hex = i := by
            by_contra hne
            have hne' : (Classical.choose hex).val ≠ i.val := fun h => hne (Subtype.ext h)
            exact Finset.disjoint_left.1
              (desc_disjoint _ hG (Classical.choose hex).property i.property hne')
              (Classical.choose_spec hex) hr
          simp only [V, if_neg hrj, dif_pos hex, hch]
        have hVj : V j = q := if_pos rfl
        have hVi : ∀ i : {i // i ∈ I.hierarchy.children j}, V i.val = (c i).2 := fun i => by
          rw [hVW i i.val (self_mem_desc _ _), (hW i).1.1]
        have hKi : ∀ i : {i // i ∈ I.hierarchy.children j}, Kt I V i.val = (c i).1.val :=
          fun i => by
            rw [Kt_congr I (V' := W i) (fun r hr => hVW i r hr), (hW i).1.2]
        have hCi : ∀ i : {i // i ∈ I.hierarchy.children j}, cost I C i.val V = cost I C i.val (W i) :=
          fun i => cost_congr I C (fun r hr => hVW i r hr)
        have hKj : Kt I V j = κ := by
          rw [Kt_decomp I hG j V, ← hc, ← Finset.sum_coe_sort (I.hierarchy.children j)]
          unfold childCount
          apply Finset.sum_congr rfl
          intro i _
          rw [hKi i, hVi i]
        calc F I C j κ q ≤ (cost I C j V : EReal) := by
              rw [F_eq I C hG]; exact iInf₂_le V ⟨hVj, hKj⟩
          _ = _ := by
              rw [hcm, cost_decomp I C hG j V, EReal.coe_add, sum_coe_ereal,
                ← Finset.sum_coe_sort (I.hierarchy.children j)]
              unfold nodeT
              rw [hVj, hKj]
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              rw [EReal.coe_add, add_comm, (hW i).2, hCi i, hVi i, hKi i]
      · push Not at hfin
        obtain ⟨i0, hi0⟩ := hfin
        have htop : childrenMinimum I C j κ q = ⊤ := by
          rw [hcm]
          apply sum_eq_top
          · intro i _
            exact EReal.add_ne_bot_iff.2 ⟨F_ne_bot I C hG _ _ _, EReal.coe_ne_bot _⟩
          · refine ⟨i0, Finset.mem_univ _, ?_⟩
            rw [hi0]; exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
        rw [htop, EReal.coe_add_top]; exact le_top
    · have htop' : childrenMinimum I C j κ q = ⊤ := htop
      rw [htop', EReal.coe_add_top]; exact le_top
  · rw [F_eq I C hG]
    unfold Fv
    apply le_iInf₂
    rintro V ⟨h1, h2⟩
    subst h1; subst h2
    let c : ChildChoice I j := fun i => (⟨Kt I V i.val, Kt_lt I V i.val⟩, V i.val)
    have hc : childCount I j c = Kt I V j := by
      rw [Kt_decomp I hG j V]
      exact Finset.sum_coe_sort (I.hierarchy.children j)
        (fun i => Kt I V i + if threshold I i ≤ (V i).val then 1 else 0)
    calc (((1 - (V j).val) * C.gamma j (Kt I V j) (V j) : ℝ) : EReal) +
          childrenMinimum I C j (Kt I V j) (V j)
        ≤ (((1 - (V j).val) * C.gamma j (Kt I V j) (V j) : ℝ) : EReal) +
          ∑ i : {i // i ∈ I.hierarchy.children j},
            ((cost I C i.val V : EReal) +
              ((((V j).val - (V i.val).val) * C.delta (j, i.val) (Kt I V i.val) (V i.val) : ℝ) :
                EReal)) := by
          gcongr
          refine iInf₂_le_of_le c hc ?_
          apply Finset.sum_le_sum
          intro i _
          gcongr
          exact F_le_cost I C hG i.val V
      _ = (cost I C j V : EReal) := by
          rw [cost_decomp I C hG j V, EReal.coe_add, sum_coe_ereal,
            ← Finset.sum_coe_sort (I.hierarchy.children j)]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [EReal.coe_add, add_comm]

theorem cm_leaf (j : Fin n) (q : Grid I) (h : I.hierarchy.children j = ∅) :
    childrenMinimum I C j 0 q = 0 := by
  have hE : IsEmpty {i // i ∈ I.hierarchy.children j} :=
    ⟨fun i => by obtain ⟨x, hx⟩ := i; rw [h] at hx; simp at hx⟩
  have hs : ∀ c : ChildChoice I j, childCount I j c = 0 := fun c => by
    unfold childCount; simp
  unfold childrenMinimum
  apply le_antisymm
  · exact iInf₂_le_of_le (fun i => (hE.false i).elim) (hs _) (by simp)
  · apply le_iInf₂
    intro c _
    simp

end Main

/-! ## The knapsack recursion N -/

section Knap

variable {n : ℕ} (I : Model n) (C : DualCoefficients I)

def T (j : Fin n) (q : Grid I) (i : Fin n) (x : Fin (I.hierarchy.descendants i).card × Grid I) :
    EReal :=
  F I C i x.1.val x.2 + (((q.val - x.2.val) * C.delta (j, i) x.1.val x.2 : ℝ) : EReal)

def cnt (i : Fin n) (x : Fin (I.hierarchy.descendants i).card × Grid I) : ℕ :=
  x.1.val + if threshold I i ≤ x.2.val then 1 else 0

theorem T_ne_bot (hG : I.hierarchy.Valid) (j : Fin n) (q : Grid I) (i : Fin n) (x) :
    T I C j q i x ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨F_ne_bot I C hG _ _ _, EReal.coe_ne_bot _⟩

def Psi (j : Fin n) (q : Grid I) (S : Finset (Fin n)) (b : ℕ) : EReal :=
  ⨅ c : (i : Fin n) → Fin (I.hierarchy.descendants i).card × Grid I,
    ⨅ (_ : ∑ i ∈ S, cnt I i (c i) = b), ∑ i ∈ S, T I C j q i (c i)

theorem Mmin_eq (j i : Fin n) (b : ℕ) (q : Grid I) :
    Mmin I C j i b q = ⨅ x : Fin (I.hierarchy.descendants i).card × Grid I,
      ⨅ (_ : cnt I i x = b), T I C j q i x := rfl

theorem Mmin_ne_bot (hG : I.hierarchy.Valid) (j i : Fin n) (b : ℕ) (q : Grid I) :
    Mmin I C j i b q ≠ ⊥ := by
  rw [Mmin_eq]
  rcases iInf2_attain (fun x => cnt I i x = b) (fun x => T I C j q i x) with ⟨x, -, h⟩ | h
  · rw [h]; exact T_ne_bot I C hG j q i x
  · rw [h]; simp

theorem Psi_ne_bot (hG : I.hierarchy.Valid) (j : Fin n) (q : Grid I) (S : Finset (Fin n))
    (b : ℕ) : Psi I C j q S b ≠ ⊥ := by
  unfold Psi
  rcases iInf2_attain (fun c : (i : Fin n) → Fin (I.hierarchy.descendants i).card × Grid I =>
      ∑ i ∈ S, cnt I i (c i) = b) (fun c => ∑ i ∈ S, T I C j q i (c i)) with ⟨c, -, h⟩ | h
  · rw [h]; exact sum_ne_bot _ _ (fun i _ => T_ne_bot I C hG j q i _)
  · rw [h]; simp

theorem Psi_empty (j : Fin n) (q : Grid I) (b : ℕ) :
    Psi I C j q ∅ b = if b = 0 then 0 else ⊤ := by
  unfold Psi
  simp only [Finset.sum_empty]
  split_ifs with hb
  · subst hb
    apply le_antisymm
    · exact iInf₂_le_of_le (dflt I) rfl le_rfl
    · exact le_iInf₂ (fun _ _ => le_rfl)
  · apply le_antisymm le_top
    exact le_iInf₂ (fun _ h => absurd h.symm hb)

theorem Psi_insert (hG : I.hierarchy.Valid) (j : Fin n) (q : Grid I) (S : Finset (Fin n))
    (i : Fin n) (hi : i ∉ S) (b : ℕ) :
    Psi I C j q (insert i S) b = ⨅ ζ : Fin (min b (I.hierarchy.descendants i).card + 1),
      Psi I C j q S (b - ζ.val) + Mmin I C j i ζ.val q := by
  apply le_antisymm
  · apply le_iInf
    intro ζ
    have hζb : ζ.val ≤ b := by have := ζ.isLt; omega
    rcases iInf2_attain (fun c : (i : Fin n) → Fin (I.hierarchy.descendants i).card × Grid I =>
        ∑ k ∈ S, cnt I k (c k) = b - ζ.val) (fun c => ∑ k ∈ S, T I C j q k (c k))
      with ⟨c, hc, hcv⟩ | htop
    · rcases iInf2_attain (fun x => cnt I i x = ζ.val) (fun x => T I C j q i x)
        with ⟨x, hx, hxv⟩ | htop2
      · have hPsi : Psi I C j q S (b - ζ.val) = ∑ k ∈ S, T I C j q k (c k) := hcv
        rw [hPsi, Mmin_eq, hxv]
        have hS : ∀ k ∈ S, Function.update c i x k = c k := fun k hk =>
          Function.update_of_ne (by rintro rfl; exact hi hk) _ _
        unfold Psi
        refine iInf₂_le_of_le (Function.update c i x) ?_ ?_
        · rw [Finset.sum_insert hi, Function.update_self, Finset.sum_congr rfl
            (fun k hk => by rw [hS k hk]), hc, hx]
          omega
        · rw [Finset.sum_insert hi, Function.update_self, Finset.sum_congr rfl
            (fun k hk => by rw [hS k hk]), add_comm]
      · rw [Mmin_eq, htop2, EReal.add_top_of_ne_bot (Psi_ne_bot I C hG j q S _)]
        exact le_top
    · have hPsi : Psi I C j q S (b - ζ.val) = ⊤ := htop
      rw [hPsi, EReal.top_add_of_ne_bot (Mmin_ne_bot I C hG j i _ q)]
      exact le_top
  · unfold Psi
    apply le_iInf₂
    intro c hc
    rw [Finset.sum_insert hi] at hc
    have hlt : cnt I i (c i) < min b (I.hierarchy.descendants i).card + 1 := by
      have h1 := (c i).1.isLt
      have h2 : cnt I i (c i) ≤ (c i).1.val + 1 := by unfold cnt; split_ifs <;> omega
      omega
    refine iInf_le_of_le ⟨cnt I i (c i), hlt⟩ ?_
    rw [Finset.sum_insert hi, add_comm (T I C j q i (c i))]
    apply add_le_add
    · exact iInf₂_le c (by show _ = b - cnt I i (c i); omega)
    · rw [Mmin_eq]; refine iInf₂_le (c i) ?_; rfl

theorem N_succ (j : Fin n) (q : Grid I) (ξ b : ℕ) :
    N I C j q (ξ + 1) b =
      ⨅ ζ : Fin (min b (I.hierarchy.descendants ((childrenList I j).getD ξ j)).card + 1),
        N I C j q ξ (b - ζ.val) + Mmin I C j ((childrenList I j).getD ξ j) ζ.val q := rfl

theorem N_eq_Psi (hG : I.hierarchy.Valid) (j : Fin n) (q : Grid I) :
    ∀ ξ, ξ ≤ (childrenList I j).length → ∀ b,
      N I C j q ξ b = Psi I C j q ((childrenList I j).take ξ).toFinset b := by
  intro ξ
  induction ξ with
  | zero =>
    intro _ b
    rw [List.take_zero, List.toFinset_nil, Psi_empty]
    rfl
  | succ ξ ih =>
    intro hξ b
    have hlt : ξ < (childrenList I j).length := hξ
    have hnd : (childrenList I j).Nodup := Finset.sort_nodup _ _
    have hget : (childrenList I j).getD ξ j = (childrenList I j)[ξ] := List.getD_eq_getElem _ _ hlt
    have hnot : (childrenList I j)[ξ] ∉ ((childrenList I j).take ξ).toFinset := by
      rw [List.mem_toFinset, List.mem_take_iff_idxOf_lt (List.getElem_mem hlt),
        hnd.idxOf_getElem]
      exact lt_irrefl _
    have htake : ((childrenList I j).take (ξ + 1)).toFinset =
        insert (childrenList I j)[ξ] ((childrenList I j).take ξ).toFinset := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
        List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
      ext x; simp [or_comm]
    rw [N_succ, htake, Psi_insert I C hG j q _ _ hnot, hget]
    apply iInf_congr
    intro ζ
    rw [ih (by omega)]

theorem cm_eq_Psi (j : Fin n) (κ : ℕ) (q : Grid I) :
    childrenMinimum I C j κ q = Psi I C j q (I.hierarchy.children j) κ := by
  unfold childrenMinimum Psi
  apply le_antisymm
  · apply le_iInf₂
    intro c hc
    refine iInf₂_le_of_le (fun i => c i.val) ?_ ?_
    · rw [← hc]; unfold childCount
      exact (Finset.sum_coe_sort (I.hierarchy.children j) (fun i => cnt I i (c i)))
    · exact le_of_eq (Finset.sum_coe_sort (I.hierarchy.children j) (fun i => T I C j q i (c i)))
  · apply le_iInf₂
    intro c hc
    let c' : (i : Fin n) → Fin (I.hierarchy.descendants i).card × Grid I := fun i =>
      if h : i ∈ I.hierarchy.children j then c ⟨i, h⟩ else dflt I i
    have hc' : ∀ i : {i // i ∈ I.hierarchy.children j}, c' i.val = c i := fun i => dif_pos i.2
    refine iInf₂_le_of_le c' ?_ ?_
    · rw [← hc, ← Finset.sum_coe_sort (I.hierarchy.children j)]
      unfold childCount
      apply Finset.sum_congr rfl
      intro i _
      show cnt I i.val (c' i.val) = _
      rw [hc' i]; rfl
    · rw [← Finset.sum_coe_sort (I.hierarchy.children j)]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro i _
      show T I C j q i.val (c' i.val) = _
      rw [hc' i]; rfl

theorem cm_eq_N (hG : I.hierarchy.Valid) (j : Fin n) (κ : ℕ) (q : Grid I) :
    childrenMinimum I C j κ q = N I C j q (childrenList I j).length κ := by
  rw [cm_eq_Psi, N_eq_Psi I C hG j q _ le_rfl, List.take_length]
  unfold childrenList
  rw [Finset.sort_toFinset]

end Knap



end

end ForestPersuasion.Symmetric.R7Aux

open ForestPersuasion.Symmetric ForestPersuasion.Symmetric.R7Aux in
theorem solution {n : ℕ} (I : Model n) (hI : I.Valid) (C : DualCoefficients I) :
    (∀ (j : Fin n) (q : Grid I), I.hierarchy.children j = ∅ →
      F I C j 0 q = (((1 - q.val) * C.gamma j 0 q : ℝ) : EReal)) ∧
    (∀ (j : Fin n) (κ : ℕ) (q : Grid I), κ < (I.hierarchy.descendants j).card →
      F I C j κ q = (((1 - q.val) * C.gamma j κ q : ℝ) : EReal) +
        childrenMinimum I C j κ q ∧
      childrenMinimum I C j κ q = N I C j q (childrenList I j).length κ) := by
  refine ⟨fun j q h => ?_, fun j κ q _ => ⟨rec_a I C hI.1 j κ q, cm_eq_N I C hI.1 j κ q⟩⟩
  rw [rec_a I C hI.1 j 0 q, cm_leaf I C j q h, add_zero]
