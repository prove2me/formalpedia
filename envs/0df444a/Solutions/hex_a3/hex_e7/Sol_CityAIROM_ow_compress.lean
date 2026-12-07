-- Prove2me | solution 1 for CityAIROM.ow_compress
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:26.964772+00:00
-- url     : https://prove2.me/submissions/c7cba5f3-4efb-4ed0-81e8-f53567f7ffa7

import Mathlib
import Definitions.hex_c9.hex_5e.Def_CityAIROM

-- ===== Basics =====
set_option linter.unusedSectionVars false

namespace CityAIROM.PSol

namespace OComp
variable {Q R α β : Type}

@[simp] lemma eval_ret' (O : Q → R) (a : α) : (OComp.ret a : OComp Q R α).eval O = a := rfl
@[simp] lemma eval_query' (O : Q → R) (q : Q) (k : R → OComp Q R α) :
    (OComp.query q k).eval O = (k (O q)).eval O := rfl
@[simp] lemma queries_ret' (O : Q → R) (a : α) : (OComp.ret a : OComp Q R α).queries O = [] := rfl
@[simp] lemma queries_query' (O : Q → R) (q : Q) (k : R → OComp Q R α) :
    (OComp.query q k).queries O = q :: (k (O q)).queries O := rfl

lemma eval_bind' (O : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind f).eval O = (f (c.eval O)).eval O := by
  induction c with
  | ret a => rfl
  | query q k ih => exact ih (O q)

lemma queries_bind' (O : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind f).queries O = c.queries O ++ (f (c.eval O)).queries O := by
  induction c with
  | ret a => rfl
  | query q k ih =>
    show q :: ((k (O q)).bind f).queries O = q :: ((k (O q)).queries O ++ _)
    rw [ih]
    rfl

end OComp

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open Finset

/-- The set of oracles consistent with `f`. -/
noncomputable def cons (f : X → Option Y) : Finset (X → Y) := by
  classical
  exact Finset.univ.filter (Consistent f)

lemma mem_cons {f : X → Option Y} {H : X → Y} : H ∈ cons f ↔ Consistent f H := by
  classical
  unfold cons
  simp

lemma cons_eq_pi (f : X → Option Y) :
    cons f = Fintype.piFinset fun x => match f x with
      | none => (Finset.univ : Finset Y)
      | some y => {y} := by
  ext H
  rw [mem_cons, Fintype.mem_piFinset]
  constructor
  · intro h x
    cases hx : f x with
    | none => simp
    | some y => simp [h x y hx]
  · intro h x y hx
    have := h x
    rw [hx] at this
    simpa using this

lemma card_cons (f : X → Option Y) :
    (cons f).card = Fintype.card Y ^ (Finset.univ.filter fun x => f x = none).card := by
  rw [cons_eq_pi, Fintype.card_piFinset]
  have : ∀ x, ((match f x with
      | none => (Finset.univ : Finset Y)
      | some y => {y}) : Finset Y).card = if f x = none then Fintype.card Y else 1 := by
    intro x
    cases f x <;> simp
  simp only [this]
  rw [Finset.prod_ite]
  simp

lemma consistent_update_iff {f : X → Option Y} {x : X} (hx : f x = none) (y : Y) (H : X → Y) :
    Consistent (Function.update f x (some y)) H ↔ Consistent f H ∧ H x = y := by
  constructor
  · intro h
    refine ⟨fun z w hz => ?_, h x y (by simp)⟩
    have hzx : z ≠ x := by rintro rfl; rw [hx] at hz; cases hz
    exact h z w (by rw [Function.update_of_ne hzx]; exact hz)
  · rintro ⟨h, hxy⟩ z w hz
    by_cases hzx : z = x
    · subst hzx
      simp at hz
      rw [hxy, hz]
    · rw [Function.update_of_ne hzx] at hz
      exact h z w hz

lemma card_cons_update {f : X → Option Y} {x : X} (hx : f x = none) (y : Y) :
    (cons (Function.update f x (some y))).card * Fintype.card Y = (cons f).card := by
  rw [card_cons, card_cons]
  have h1 : (Finset.univ.filter fun z => Function.update f x (some y) z = none) =
      (Finset.univ.filter fun z => f z = none).erase x := by
    ext z
    by_cases hzx : z = x
    · subst hzx; simp
    · simp [hzx, Function.update_of_ne hzx]
  rw [h1, Finset.card_erase_of_mem (by simp [hx]), ← pow_succ]
  congr 1
  have : 0 < (Finset.univ.filter fun z => f z = none).card :=
    Finset.card_pos.mpr ⟨x, by simp [hx]⟩
  omega

/-- Fiber decomposition of a consistent set along an unfixed point. -/
lemma card_cons_filter_split {f : X → Option Y} {x : X} (hx : f x = none) (E : (X → Y) → Prop)
    [DecidablePred E] :
    ((cons f).filter E).card =
      ∑ y : Y, ((cons (Function.update f x (some y))).filter E).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun H => H x) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  ext H
  simp only [Finset.mem_filter, mem_cons, consistent_update_iff hx]
  tauto

/-- `fixOf I v` fixes exactly the points of `I`, to the values of `v`. -/
def fixOf (I : Finset X) (v : X → Y) : X → Option Y := fun x => if x ∈ I then some (v x) else none

lemma fixedCard_fixOf (I : Finset X) (v : X → Y) : fixedCard (fixOf I v) = I.card := by
  unfold fixedCard fixOf
  congr 1
  ext x
  by_cases h : x ∈ I <;> simp [h]

lemma mem_cons_fixOf {I : Finset X} {v : X → Y} {H : X → Y} :
    H ∈ cons (fixOf I v) ↔ ∀ x ∈ I, H x = v x := by
  rw [mem_cons]
  constructor
  · intro h x hx
    exact h x (v x) (by simp [fixOf, hx])
  · intro h x y hxy
    unfold fixOf at hxy
    by_cases hx : x ∈ I
    · simp [hx] at hxy; rw [h x hx, hxy]
    · simp [hx] at hxy

lemma card_cons_fixOf (I : Finset X) (v : X → Y) :
    (cons (fixOf I v)).card * Fintype.card Y ^ I.card = Fintype.card Y ^ Fintype.card X := by
  rw [card_cons]
  have : (Finset.univ.filter fun x => fixOf I v x = none) = Iᶜ := by
    ext x; by_cases h : x ∈ I <;> simp [fixOf, h]
  rw [this, Finset.card_compl, ← pow_add, Nat.sub_add_cancel (Finset.card_le_univ I)]

end CityAIROM.PSol

-- ===== Compress =====
set_option linter.unusedSectionVars false

namespace CityAIROM.PSol

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

open Finset

/-- Two oracles agreeing on every point queried in both runs give the same run. -/
lemma run_agree {α : Type} (c : OComp X Y α) (H H' : X → Y)
    (h : ∀ z, z ∈ c.queries H → z ∈ c.queries H' → H z = H' z) :
    c.eval H = c.eval H' ∧ c.queries H = c.queries H' := by
  induction c with
  | ret a => exact ⟨rfl, rfl⟩
  | query q k ih =>
    have hq : H q = H' q := h q (by simp) (by simp)
    simp only [OComp.eval_query', OComp.queries_query', hq]
    have := ih (H' q) (fun z hz hz' => h z (by simp [hq, hz]) (by simp [hz']))
    exact ⟨this.1, by rw [this.2]⟩

/-- Rank of `y` in a fixed enumeration of `Y`. -/
noncomputable def rk (y : Y) : ℕ := (Fintype.equivFin Y y : ℕ)

lemma rk_inj : Function.Injective (rk : Y → ℕ) := by
  intro a b h
  unfold rk at h
  exact (Fintype.equivFin Y).injective (Fin.ext h)

/-- The structure extracted by the greedy encoder. -/
def Good (A : Y → OComp X Y X) (g : ℕ) (H : X → Y) (Xg : Finset X) (ys : ℕ → Y)
    (xs : ℕ → X) : Prop :=
  (∀ i < g, ∀ j < g, i < j → rk (ys i) < rk (ys j)) ∧
  Xg = (Finset.range g).image xs ∧
  (∀ i < g, (A (ys i)).eval H = xs i ∧ H (xs i) = ys i ∧
    ∀ z ∈ (A (ys i)).queries H, z ∈ Xg → ∃ j ≤ i, z = xs j)

lemma ys_unique (g : ℕ) (ys ys' : ℕ → Y)
    (h1 : ∀ i < g, ∀ j < g, i < j → rk (ys i) < rk (ys j))
    (h2 : ∀ i < g, ∀ j < g, i < j → rk (ys' i) < rk (ys' j))
    (himg : (Finset.range g).image ys = (Finset.range g).image ys') :
    ∀ i < g, ys i = ys' i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have hm1 : ys i ∈ (Finset.range g).image ys' := by
    rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  have hm2 : ys' i ∈ (Finset.range g).image ys := by
    rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp hm1
  obtain ⟨k', hk2, hk2'⟩ := Finset.mem_image.mp hm2
  rw [Finset.mem_range] at hk hk2
  have hki : i ≤ k := by
    by_contra hlt
    push Not at hlt
    have := ih k hlt hk
    -- ys k = ys' k = ys i, contradiction with strictness
    have e : ys k = ys i := by rw [this, hk']
    have := h1 k hk i hi hlt
    rw [e] at this; exact lt_irrefl _ this
  have hk'i : i ≤ k' := by
    by_contra hlt
    push Not at hlt
    have := ih k' hlt hk2
    have e : ys' k' = ys' i := by rw [← this, hk2']
    have := h2 k' hk2 i hi hlt
    rw [e] at this; exact lt_irrefl _ this
  have a1 : rk (ys' i) ≤ rk (ys' k) := by
    rcases Nat.eq_or_lt_of_le hki with h | h
    · rw [h]
    · exact (h2 i hi k hk h).le
  have a2 : rk (ys i) ≤ rk (ys k') := by
    rcases Nat.eq_or_lt_of_le hk'i with h | h
    · rw [h]
    · exact (h1 i hi k' hk2 h).le
  rw [hk'] at a1
  rw [hk2'] at a2
  exact rk_inj (le_antisymm a2 a1)

lemma decode (A : Y → OComp X Y X) (g : ℕ) (H H' : X → Y) (Xg : Finset X) (ys : ℕ → Y)
    (xs xs' : ℕ → X) (hG : Good A g H Xg ys xs) (hG' : Good A g H' Xg ys xs')
    (hout : ∀ z, z ∉ Xg → H z = H' z) : H = H' := by
  obtain ⟨hmono, hX, hrun⟩ := hG
  obtain ⟨-, hX', hrun'⟩ := hG'
  have hxs : ∀ i < g, xs i = xs' i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    intro hi
    obtain ⟨e1, e2, e3⟩ := hrun i hi
    obtain ⟨e1', e2', e3'⟩ := hrun' i hi
    have hag : ∀ z, z ∈ (A (ys i)).queries H → z ∈ (A (ys i)).queries H' → H z = H' z := by
      intro z hz hz'
      by_cases hzX : z ∈ Xg
      · obtain ⟨j, hj, rfl⟩ := e3 z hz hzX
        obtain ⟨k, hk, hk'⟩ := e3' (xs j) hz' hzX
        have hjg : j < g := lt_of_le_of_lt hj hi
        have hkg : k < g := lt_of_le_of_lt hk hi
        rw [(hrun j hjg).2.1, hk', (hrun' k hkg).2.1]
        -- ys j = ys k
        rcases Nat.lt_or_ge j i with hji | hji
        · -- xs j = xs' j
          have hxj := ih j hji hjg
          rcases Nat.lt_or_ge k i with hki | hki
          · have hxk := ih k hki hkg
            have : xs j = xs k := by rw [hk', ← hxk]
            have h1 := (hrun j hjg).2.1
            have h2 := (hrun k hkg).2.1
            rw [this] at h1; rw [← h1, h2]
          · have hk_eq : k = i := le_antisymm hk hki
            subst hk_eq
            have h1 := (hrun' j hjg).2.1
            rw [← hxj, hk'] at h1
            have h2 := (hrun' k hkg).2.1
            rw [h1] at h2; exact h2
        · have hj_eq : j = i := le_antisymm hj hji
          subst hj_eq
          rcases Nat.lt_or_ge k j with hkj | hkj
          · have hxk := ih k hkj hkg
            have h1 := (hrun k hkg).2.1
            rw [hxk, ← hk'] at h1
            have h2 := (hrun j hjg).2.1
            rw [h1] at h2; exact h2.symm
          · have hk_eq : k = j := le_antisymm hk hkj
            rw [hk_eq]
      · exact hout z hzX
    have := run_agree (A (ys i)) H H' hag
    rw [← e1, ← e1', this.1]
  funext z
  by_cases hzX : z ∈ Xg
  · rw [hX] at hzX
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hzX
    rw [Finset.mem_range] at hj
    rw [(hrun j hj).2.1, hxs j hj, (hrun' j hj).2.1]
  · exact hout z hzX

/-- Element of least rank (or `d` if `I` is empty). -/
noncomputable def pickMin (I : Finset Y) (d : Y) : Y := by
  classical
  exact if h : I.Nonempty then Classical.choose (I.exists_min_image rk h) else d

lemma pickMin_spec {I : Finset Y} (d : Y) (h : I.Nonempty) :
    pickMin I d ∈ I ∧ ∀ y ∈ I, rk (pickMin I d) ≤ rk y := by
  unfold pickMin
  simp only [dif_pos h]
  exact Classical.choose_spec (I.exists_min_image rk h)

/-- Points queried or output by `A y`. -/
def glist (A : Y → OComp X Y X) (H : X → Y) (y : Y) : List X :=
  (A y).queries H ++ [(A y).eval H]

/-- The greedy sequence of remaining good images. -/
noncomputable def Iseq (A : Y → OComp X Y X) (H : X → Y) (d : Y) (I0 : Finset Y) :
    ℕ → Finset Y
  | 0 => I0
  | n + 1 => Iseq A H d I0 n \ ((glist A H (pickMin (Iseq A H d I0 n) d)).map H).toFinset

lemma Iseq_anti (A : Y → OComp X Y X) (H : X → Y) (d : Y) (I0 : Finset Y) {i j : ℕ}
    (hij : i ≤ j) : Iseq A H d I0 j ⊆ Iseq A H d I0 i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact le_trans Finset.sdiff_subset ih

lemma Iseq_card (A : Y → OComp X Y X) {T : ℕ} (hA : ∀ y, (A y).QueryBounded T) (H : X → Y)
    (d : Y) (I0 : Finset Y) (n : ℕ) : I0.card ≤ (Iseq A H d I0 n).card + n * (T + 1) := by
  induction n with
  | zero => simp [Iseq]
  | succ n ih =>
    have h1 := Finset.card_le_card_sdiff_add_card (s := Iseq A H d I0 n)
      (t := ((glist A H (pickMin (Iseq A H d I0 n) d)).map H).toFinset)
    have h2 : (((glist A H (pickMin (Iseq A H d I0 n) d)).map H).toFinset).card ≤ T + 1 := by
      refine le_trans (List.toFinset_card_le _) ?_
      simp only [List.length_map, glist, List.length_append, List.length_singleton]
      have := hA (pickMin (Iseq A H d I0 n) d) H
      omega
    show I0.card ≤ (Iseq A H d I0 n \ _).card + (n + 1) * (T + 1)
    have : (n + 1) * (T + 1) = n * (T + 1) + (T + 1) := by ring
    omega

theorem greedy_good (A : Y → OComp X Y X) {T : ℕ} (hA : ∀ y, (A y).QueryBounded T)
    (H : X → Y) (d : Y) (g : ℕ)
    (hI : g * (T + 1) ≤ (Finset.univ.filter fun y => H ((A y).eval H) = y).card) :
    let I0 := Finset.univ.filter fun y => H ((A y).eval H) = y
    let ys : ℕ → Y := fun i => pickMin (Iseq A H d I0 i) d
    let xs : ℕ → X := fun i => (A (ys i)).eval H
    Good A g H ((Finset.range g).image xs) ys xs := by
  intro I0 ys xs
  have hne : ∀ i < g, (Iseq A H d I0 i).Nonempty := by
    intro i hi
    rw [← Finset.card_pos]
    have h1 : I0.card ≤ (Iseq A H d I0 i).card + i * (T + 1) := Iseq_card A hA H d I0 i
    have hI' : g * (T + 1) ≤ I0.card := hI
    have h2 : (i + 1) * (T + 1) ≤ g * (T + 1) := Nat.mul_le_mul_right _ hi
    have h3 : (i + 1) * (T + 1) = i * (T + 1) + (T + 1) := by ring
    omega
  have hmem : ∀ i < g, ys i ∈ Iseq A H d I0 i := fun i hi => (pickMin_spec d (hne i hi)).1
  have hinv : ∀ i < g, H (xs i) = ys i := by
    intro i hi
    have := Iseq_anti A H d I0 (Nat.zero_le i) (hmem i hi)
    exact (Finset.mem_filter.mp this).2
  have hout : ∀ i j, i < j → j < g → ys j ∉ ((glist A H (ys i)).map H).toFinset := by
    intro i j hij hj
    have := Iseq_anti A H d I0 (Nat.succ_le_of_lt hij) (hmem j hj)
    exact (Finset.mem_sdiff.mp this).2
  have hxs_in : ∀ i, xs i ∈ glist A H (ys i) := fun i => by simp [glist, xs]
  refine ⟨?_, rfl, ?_⟩
  · intro i hi j hj hij
    have hle := (pickMin_spec d (hne i hi)).2 (ys j) (Iseq_anti A H d I0 hij.le (hmem j hj))
    have hne' : ys j ≠ ys i := by
      intro h
      apply hout i j hij hj
      have hm : ys i ∈ ((glist A H (ys i)).map H).toFinset := by
        rw [List.mem_toFinset]
        have := List.mem_map_of_mem (f := H) (hxs_in i)
        rwa [hinv i hi] at this
      rw [h]; exact hm
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · exact absurd (rk_inj h).symm hne'
  · intro i hi
    refine ⟨rfl, hinv i hi, ?_⟩
    intro z hz hzX
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hzX
    rw [Finset.mem_range] at hj
    refine ⟨j, ?_, rfl⟩
    by_contra hji
    push Not at hji
    apply hout i j hji hj
    rw [← hinv j hj]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (by simp [glist, hz]))

lemma good_transport {A : Y → OComp X Y X} {g : ℕ} {H : X → Y} {Xg : Finset X} {ys ys' : ℕ → Y}
    {xs : ℕ → X} (h : ∀ i < g, ys i = ys' i) (hG : Good A g H Xg ys xs) :
    Good A g H Xg ys' xs := by
  obtain ⟨h1, h2, h3⟩ := hG
  refine ⟨fun i hi j hj hij => ?_, h2, fun i hi => ?_⟩
  · rw [← h i hi, ← h j hj]; exact h1 i hi j hj hij
  · rw [← h i hi]; exact h3 i hi

lemma card_target (g : ℕ) (y0 : Y) :
    ((Finset.univ.filter fun t : Finset Y × Finset X × (X → Y) =>
      t.1.card = g ∧ t.2.1.card = g ∧ ∀ z ∈ t.2.1, t.2.2 z = y0).card) *
        Fintype.card Y ^ g =
      (Fintype.card Y).choose g * (Fintype.card X).choose g * Fintype.card Y ^ Fintype.card X := by
  have e1 : (Finset.univ.filter fun t : Finset Y × Finset X × (X → Y) =>
      t.1.card = g ∧ t.2.1.card = g ∧ ∀ z ∈ t.2.1, t.2.2 z = y0) =
      (Finset.powersetCard g (Finset.univ : Finset Y)) ×ˢ
        (Finset.univ.filter fun bc : Finset X × (X → Y) =>
          bc.1.card = g ∧ ∀ z ∈ bc.1, bc.2 z = y0) := by
    ext t
    simp [Finset.mem_powersetCard]
  have e2 : (Finset.univ.filter fun bc : Finset X × (X → Y) =>
          bc.1.card = g ∧ ∀ z ∈ bc.1, bc.2 z = y0).card =
      ∑ b ∈ Finset.powersetCard g (Finset.univ : Finset X), (cons (fixOf b fun _ => y0)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b.card = g
    · rw [if_pos hb, ← Finset.card_filter]
      congr 1
      ext c
      simp [hb, mem_cons_fixOf]
    · simp [hb]
  rw [e1, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, e2, mul_assoc,
    Finset.sum_mul, mul_assoc ((Fintype.card Y).choose g)]
  congr 1
  rw [Finset.sum_congr rfl fun b hb =>
    (show (cons (fixOf b fun _ => y0)).card * Fintype.card Y ^ g =
        Fintype.card Y ^ Fintype.card X by
      rw [← (Finset.mem_powersetCard.mp hb).2]; exact card_cons_fixOf b (fun _ => y0))]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]

theorem compress_count (A : Y → OComp X Y X) {T : ℕ} (hA : ∀ y, (A y).QueryBounded T)
    (m g : ℕ) (hg : g * (T + 1) ≤ m) :
    (Finset.univ.filter fun H : X → Y =>
      m ≤ (Finset.univ.filter fun y => H ((A y).eval H) = y).card).card * Fintype.card Y ^ g ≤
      (Fintype.card Y).choose g * (Fintype.card X).choose g *
        Fintype.card Y ^ Fintype.card X := by
  classical
  set G := (Finset.univ.filter fun H : X → Y =>
      m ≤ (Finset.univ.filter fun y => H ((A y).eval H) = y).card)
  rcases Nat.eq_zero_or_pos g with hg0 | hgpos
  · subst hg0
    simp only [pow_zero, mul_one, Nat.choose_zero_right, one_mul]
    rw [← Fintype.card_fun]
    exact Finset.card_le_univ _
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y0⟩⟩
  · have : G = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro H hH
      have h1 := (Finset.mem_filter.mp hH).2
      have h2 : (Finset.univ.filter fun y => H ((A y).eval H) = y).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y; exact hY.elim y
      have : 1 ≤ g * (T + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    rw [this]; simp
  -- the encoding
  let ysOf : (X → Y) → ℕ → Y := fun H i =>
    pickMin (Iseq A H y0 (Finset.univ.filter fun y => H ((A y).eval H) = y) i) y0
  let xsOf : (X → Y) → ℕ → X := fun H i => (A (ysOf H i)).eval H
  let XgOf : (X → Y) → Finset X := fun H => (Finset.range g).image (xsOf H)
  let Φ : (X → Y) → Finset Y × Finset X × (X → Y) := fun H =>
    ((Finset.range g).image (ysOf H), XgOf H, fun z => if z ∈ XgOf H then y0 else H z)
  have hgood : ∀ H ∈ G, Good A g H (XgOf H) (ysOf H) (xsOf H) := by
    intro H hH
    exact greedy_good A hA H y0 g (le_trans hg (Finset.mem_filter.mp hH).2)
  let Tgt := (Finset.univ.filter fun t : Finset Y × Finset X × (X → Y) =>
      t.1.card = g ∧ t.2.1.card = g ∧ ∀ z ∈ t.2.1, t.2.2 z = y0)
  have hmaps : ∀ H ∈ G, Φ H ∈ Tgt := by
    intro H hH
    obtain ⟨h1, -, h3⟩ := hgood H hH
    have hyinj : Set.InjOn (ysOf H) (Finset.range g : Set ℕ) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := h1 i hi j hj h; rw [hij] at this; exact lt_irrefl _ this
      · have := h1 j hj i hi h; rw [hij] at this; exact lt_irrefl _ this
    have hxinj : Set.InjOn (xsOf H) (Finset.range g : Set ℕ) := by
      intro i hi j hj hij
      have hi' := hi; have hj' := hj
      simp only [Finset.coe_range, Set.mem_Iio] at hi' hj'
      apply hyinj hi hj
      rw [← (h3 i hi').2.1, ← (h3 j hj').2.1, hij]
    simp only [Tgt, Φ, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hyinj, Finset.card_range]
    · rw [Finset.card_image_of_injOn hxinj, Finset.card_range]
    · intro z hz; simp [hz]
  have hinj : Set.InjOn Φ (G : Set (X → Y)) := by
    intro H hH H' hH' hΦ
    have hG := hgood H hH
    have hG' := hgood H' hH'
    simp only [Φ, Prod.mk.injEq] at hΦ
    obtain ⟨hY, hX, hR⟩ := hΦ
    have hys := ys_unique g (ysOf H) (ysOf H') hG.1 hG'.1 hY
    have hG'' : Good A g H' (XgOf H) (ysOf H) (xsOf H') := by
      rw [hX]
      exact good_transport (fun i hi => (hys i hi).symm) hG'
    refine decode A g H H' (XgOf H) (ysOf H) (xsOf H) (xsOf H') hG hG'' ?_
    intro z hz
    have := congrFun hR z
    simp only [hz, if_false] at this
    rw [hX] at hz
    simpa [hz] using this
  have hle : G.card ≤ Tgt.card := Finset.card_le_card_of_injOn Φ hmaps hinj
  calc G.card * Fintype.card Y ^ g ≤ Tgt.card * Fintype.card Y ^ g := Nat.mul_le_mul_right _ hle
    _ = _ := card_target g y0

theorem ow_compress' {S T : ℕ} (A : Fin (2 ^ S) → Y → OComp X Y X)
    (hA : ∀ s y, (A s y).QueryBounded T)
    (adv : (X → Y) → Fin (2 ^ S)) (m g : ℕ) (hg : g * (T + 1) ≤ m) :
    prob (fun H : X → Y => m ≤ (inverted A (adv H) H).card) ≤
      2 ^ S * ((Fintype.card Y).choose g : ℝ) * ((Fintype.card X).choose g : ℝ) /
        (Fintype.card Y : ℝ) ^ g := by
  classical
  set M := Fintype.card Y
  set N := Fintype.card X
  have hRHS : 0 ≤ 2 ^ S * ((M.choose g : ℕ) : ℝ) * ((N.choose g : ℕ) : ℝ) / (M : ℝ) ^ g := by
    positivity
  -- the event and its count
  have hcount : ∀ inst, (@Finset.filter _ (fun H : X → Y => m ≤ (inverted A (adv H) H).card)
      inst Finset.univ).card * M ^ g ≤ 2 ^ S * (M.choose g * N.choose g * M ^ N) := by
    intro inst
    have hsub : (@Finset.filter _ (fun H : X → Y => m ≤ (inverted A (adv H) H).card)
        inst Finset.univ) ⊆ (Finset.univ : Finset (Fin (2 ^ S))).biUnion fun s =>
          Finset.univ.filter fun H : X → Y =>
            m ≤ (Finset.univ.filter fun y => H ((A s y).eval H) = y).card := by
      intro H hH
      rw [Finset.mem_biUnion]
      refine ⟨adv H, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_filter] at hH ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have := hH.2
      unfold inverted at this
      convert this using 2
    have h1 := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    calc _ ≤ (∑ s : Fin (2 ^ S), (Finset.univ.filter fun H : X → Y =>
            m ≤ (Finset.univ.filter fun y => H ((A s y).eval H) = y).card).card) * M ^ g :=
          Nat.mul_le_mul_right _ h1
      _ = ∑ s : Fin (2 ^ S), (Finset.univ.filter fun H : X → Y =>
            m ≤ (Finset.univ.filter fun y => H ((A s y).eval H) = y).card).card * M ^ g :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _s : Fin (2 ^ S), M.choose g * N.choose g * M ^ N :=
          Finset.sum_le_sum fun s _ => compress_count (A s) (hA s) m g hg
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold prob
  rw [Fintype.card_fun]
  rcases Nat.eq_zero_or_pos (M ^ N) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; push_cast at hRHS ⊢; exact hRHS
  rcases Nat.eq_zero_or_pos (M ^ g) with hg0 | hgpos
  · -- M = 0 and g ≥ 1: the event is empty
    have hM : M = 0 := by
      by_contra h; exact absurd hg0 (pow_ne_zero _ h)
    have hg1 : g ≠ 0 := by rintro rfl; simp at hg0
    have hempty : ∀ inst, (@Finset.filter _ (fun H : X → Y => m ≤ (inverted A (adv H) H).card)
        inst Finset.univ) = ∅ := by
      intro inst
      rw [Finset.eq_empty_iff_forall_notMem]
      intro H hH
      have h1 := (Finset.mem_filter.mp hH).2
      have h2 : (inverted A (adv H) H).card ≤ M := le_trans (Finset.card_le_univ _) le_rfl
      have : 1 ≤ g * (T + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    push_cast at hRHS ⊢; exact hRHS
  have hpos' : (0 : ℝ) < ((M ^ N : ℕ) : ℝ) := by exact_mod_cast hpos
  have hgpos' : (0 : ℝ) < (M : ℝ) ^ g := by exact_mod_cast hgpos
  rw [div_le_div_iff₀ hpos' hgpos']
  have key : ∀ n : ℕ, n * M ^ g ≤ 2 ^ S * (M.choose g * N.choose g * M ^ N) →
      (n : ℝ) * (M : ℝ) ^ g ≤ 2 ^ S * ((M.choose g : ℕ) : ℝ) * ((N.choose g : ℕ) : ℝ) *
        ((M ^ N : ℕ) : ℝ) := by
    intro n hn
    have : ((n * M ^ g : ℕ) : ℝ) ≤ ((2 ^ S * (M.choose g * N.choose g * M ^ N) : ℕ) : ℝ) := by
      exact_mod_cast hn
    push_cast at this ⊢
    linarith
  exact key _ (hcount _)

end CityAIROM.PSol

open CityAIROM in
theorem solution {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {S T : ℕ} (A : Fin (2 ^ S) → Y → OComp X Y X) (hA : ∀ s y, (A s y).QueryBounded T)
    (adv : (X → Y) → Fin (2 ^ S)) (m g : ℕ) (hg : g * (T + 1) ≤ m) :
    prob (fun H : X → Y => m ≤ (inverted A (adv H) H).card) ≤
      2 ^ S * ((Fintype.card Y).choose g : ℝ) * ((Fintype.card X).choose g : ℝ) /
        (Fintype.card Y : ℝ) ^ g := by
  exact CityAIROM.PSol.ow_compress' A hA adv m g hg
