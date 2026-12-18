-- Prove2me | solution 1 for WeldedTreeHard.observation_4_21
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:29:26.251414+00:00
-- url     : https://prove2.me/submissions/7ad2b06d-a90e-47c2-8072-d4ab210ba84f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape
import Theorems.hex_63.hex_35.Thm_WeldedTreeHard_lemma_4_16

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance
open Classical

open WeldedTreeHard

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace O421

open WeldedTreeHard

variable {n : ℕ}

lemma addPair_apply {s : ℕ} (I : InjDb s) (x y : Fin s) (hx : I x = none)
    (hy : I.symm y = none) (u : Fin s) :
    (I.addPair x y) u = if u = x then some y else I u := by
  unfold InjDb.addPair
  rw [dif_pos ⟨hx, hy⟩]
  rfl

lemma addPair_of_not {s : ℕ} (I : InjDb s) (x y : Fin s) (h : ¬ (I x = none ∧ I.symm y = none)) :
    I.addPair x y = I := by
  unfold InjDb.addPair
  rw [dif_neg h]

lemma mem_recs_unpack {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (θ : Edge × Edge)
    (h : θ ∈ recs C) :
    ∃ (b : PClass n l) (i j : Fin (classSize l G b)), C b i = some j ∧
      θ = (((edgeIdx l G b).symm i).1, ((edgeIdx l G b).symm j).1) := by
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product] at h
  obtain ⟨b, ⟨i, j⟩, hij, hθ⟩ := h
  exact ⟨b, i, j, hij, hθ.symm⟩

lemma mem_recs_pack {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (i j : Fin (classSize l G b)) (h : C b i = some j) :
    (((edgeIdx l G b).symm i).1, ((edgeIdx l G b).symm j).1) ∈ recs C := by
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product]
  exact ⟨b, (i, j), h, rfl⟩

/-- `C0 ⊆ C` record-wise. -/
def DbSub {l : ℕ} {G : WeldedInstance n} (C0 C : EdgeDb l G) : Prop :=
  ∀ b u v, C0 b u = some v → C b u = some v

lemma recs_mono {l : ℕ} {G : WeldedInstance n} {C0 C : EdgeDb l G} (h : DbSub C0 C) :
    recs C0 ⊆ recs C := by
  intro θ hθ
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product] at hθ ⊢
  obtain ⟨b, jj, hjj, hθ⟩ := hθ
  exact ⟨b, jj, h b jj.1 jj.2 hjj, hθ⟩

lemma eAlpha_spec (G : WeldedInstance n) (v : ℕ) (α : Fin 3) (e : Edge)
    (h : G.eAlpha v α = some e) : e ∈ G.edges ∧ G.color e = α ∧ e.Incident n v := by
  unfold eAlpha at h
  split_ifs at h with h'
  cases h
  exact Classical.choose_spec h'

lemma permData_spec {l : ℕ} (G : WeldedInstance n) (v : ℕ) (α : Fin 3) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (t : Bool) (h : permData l G v α = some ⟨b, e, t⟩) :
    G.eAlpha v α = some e.1 ∧ t = decide (v = e.1.tail) ∧ (v = e.1.tail ∨ v = e.1.head n) := by
  unfold permData at h
  split_ifs at h with hv
  rcases he : G.eAlpha v α with _ | e0
  · rw [he] at h; simp at h
  · rw [he] at h
    simp only at h
    split_ifs at h with h'
    simp only [Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨hb, hrest⟩ := h
    subst hb
    simp only [heq_eq_eq, Prod.mk.injEq] at hrest
    obtain ⟨he', ht⟩ := hrest
    subst he'
    obtain ⟨_, _, _, hinc⟩ := h'.2
    exact ⟨rfl, ht.symm, hinc⟩

/-! ### Nonnegativity of the weights -/

lemma kappa_nonneg {l : ℕ} (G : WeldedInstance n) (α : Fin 3) (u v : ℕ) : 0 ≤ kappa l G α u v := by
  unfold kappa
  split
  · split_ifs <;> positivity
  · exact le_rfl

lemma kap_nonneg {l : ℕ} (G : WeldedInstance n) (β : Fin 3) (u v : Option ℕ) :
    0 ≤ kap l G β u v := by
  unfold kap
  split
  · split_ifs
    · split
      · exact kappa_nonneg G _ _ _
      · exact le_rfl
    · exact zero_le_one
    · exact le_rfl
  · split_ifs
    · exact zero_le_one
    · exact le_rfl

lemma muH_nonneg {l : ℕ} (G : WeldedInstance n) (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (H : Finset (List (Fin 3))) (ϕ : List (Fin 3) → Option ℕ) : 0 ≤ muH l G ρ σ H ϕ := by
  unfold muH
  apply mul_nonneg
  · split_ifs <;> norm_num
  · exact Finset.prod_nonneg (fun s _ => kap_nonneg G _ _ _)

/-! ### Extensions of types (i)–(iii) keep `H` and enlarge the outside support -/

lemma ext_H {l : ℕ} {G : WeldedInstance n} {W : Type*} (a : QReg n × W) (g : AGroup l G)
    (hI : g.IsTypeI_III) (z : AVal) : (g.ext l G a z).H = g.base.H := by
  cases g with
  | inv D => cases z <;> rfl
  | forw D w => cases z <;> rfl
  | outE D =>
    cases z with
    | edge z' =>
      simp only [AGroup.ext, AGroup.base]
      split
      · split
        · split <;> rfl
        · rfl
      · rfl
    | loc x => rfl
    | lab x => rfl
    | one => rfl
  | inE D τ => exact absurd hI (by simp [AGroup.IsTypeI_III])

lemma suppOf_mono {l : ℕ} {G : WeldedInstance n} {dL dL' : Finset ℕ} {R R' : Finset (Edge × Edge)}
    (h1 : dL ⊆ dL') (h2 : R ⊆ R') : suppOf l G dL R ⊆ suppOf l G dL' R' := by
  unfold suppOf
  apply Finset.union_subset_union
  · exact Finset.filter_subset_filter _ h1
  · exact Finset.biUnion_subset_biUnion_of_subset_left _ h2

lemma domLout_mono {l : ℕ} {G : WeldedInstance n} {D D' : Desc l G} (h : D.P ⊆ D'.P) :
    D.domLout ⊆ D'.domLout := by
  unfold Desc.domLout
  exact Finset.biUnion_subset_biUnion_of_subset_left _ h

lemma addRec_dbSub {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) : DbSub C (addRec C b e f) := by
  intro b' u v h
  unfold addRec
  by_cases hb : b' = b
  · subst hb
    rw [Function.update_self]
    by_cases hc : C b' (edgeIdx l G b' e) = none ∧ (C b').symm (edgeIdx l G b' f) = none
    · rw [addPair_apply _ _ _ hc.1 hc.2]
      have hu : u ≠ edgeIdx l G b' e := by
        rintro rfl; rw [hc.1] at h; exact absurd h (by simp)
      rw [if_neg hu]; exact h
    · rw [addPair_of_not _ _ _ hc]; exact h
  · rw [Function.update_of_ne hb]; exact h

lemma suppOut_mono {l : ℕ} {G : WeldedInstance n} {W : Type*} (ρ : Fin 3 × Edge × Edge)
    (a : QReg n × W) (g : AGroup l G) (hI : g.IsTypeI_III) (z : AVal) :
    g.base.suppOut ρ ⊆ (g.ext l G a z).suppOut ρ := by
  cases g with
  | inv D =>
    cases z with
    | loc x =>
      exact suppOf_mono (domLout_mono (Finset.subset_insert _ _)) le_rfl
    | lab _ => exact le_rfl
    | edge _ => exact le_rfl
    | one => exact le_rfl
  | forw D w =>
    cases z with
    | lab x =>
      exact suppOf_mono (domLout_mono (Finset.subset_insert _ _)) le_rfl
    | loc _ => exact le_rfl
    | edge _ => exact le_rfl
    | one => exact le_rfl
  | outE D =>
    cases z with
    | edge z' =>
      simp only [AGroup.ext, AGroup.base]
      split
      · split
        · split
          · apply suppOf_mono le_rfl
            unfold Desc.outRecs
            apply Finset.insert_subset_insert
            split_ifs
            · exact recs_mono (addRec_dbSub _ _ _ _)
            · exact recs_mono (addRec_dbSub _ _ _ _)
          · exact le_rfl
        · exact le_rfl
      · exact le_rfl
    | loc _ => exact le_rfl
    | lab _ => exact le_rfl
    | one => exact le_rfl
  | inE D τ => exact absurd hI (by simp [AGroup.IsTypeI_III])

lemma good_mono {l : ℕ} {G : WeldedInstance n} {W : Type*} (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (a : QReg n × W) (g : AGroup l G) (hI : g.IsTypeI_III) (z : AVal)
    (ϕ : List (Fin 3) → Option ℕ) (h : Good l G ρ σ (g.ext l G a z) ϕ) :
    Good l G ρ σ g.base ϕ := by
  have hH := ext_H a g hI z
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [hH] at h1 h2 h3 h4
  refine ⟨h1, h2, ?_, h4⟩
  intro τ hτ hne
  exact (h3 τ hτ hne).mono_right (suppOut_mono ρ a g hI z)

/-! ### The good weight -/

lemma diff_eq {l : ℕ} {G : WeldedInstance n} {W : Type*} (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (a : QReg n × W) (g : AGroup l G) (hI : g.IsTypeI_III) (z : AVal) :
    pDesc l G ρ σ g.base - pDesc l G ρ σ (g.ext l G a z) =
      ∑ ϕ : PhiH n g.base.H, muH l G ρ σ g.base.H (toTotal ϕ) *
        (if Good l G ρ σ g.base (toTotal ϕ) ∧ ¬ Good l G ρ σ (g.ext l G a z) (toTotal ϕ)
          then 1 else 0) := by
  unfold pDesc probMu
  rw [ext_H a g hI z, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ϕ _
  by_cases h1 : Good l G ρ σ g.base (toTotal ϕ)
  · by_cases h2 : Good l G ρ σ (g.ext l G a z) (toTotal ϕ)
    · simp [h1, h2]
    · simp [h1, h2]
  · have h2 : ¬ Good l G ρ σ (g.ext l G a z) (toTotal ϕ) :=
      fun h => h1 (good_mono ρ σ a g hI z _ h)
    simp [h1, h2]

lemma part1 {l : ℕ} {G : WeldedInstance n} {W : Type*} (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (a : QReg n × W) (g : AGroup l G) (hI : g.IsTypeI_III) (d : AVal → ℂ) :
    (∑ ϕ : PhiH n g.base.H, if Good l G ρ σ g.base (toTotal ϕ) then
        muH l G ρ σ g.base.H (toTotal ϕ) *
          ∑ z ∈ (g.Zset l G ρ σ a).filter
              (fun z => ¬ Good l G ρ σ (g.ext l G a z) (toTotal ϕ)), ‖d z‖ ^ 2
      else 0) =
      ∑ z ∈ g.Zset l G ρ σ a,
        ‖d z‖ ^ 2 * (pDesc l G ρ σ g.base - pDesc l G ρ σ (g.ext l G a z)) := by
  have hR : (∑ z ∈ g.Zset l G ρ σ a,
        ‖d z‖ ^ 2 * (pDesc l G ρ σ g.base - pDesc l G ρ σ (g.ext l G a z))) =
      ∑ ϕ : PhiH n g.base.H, ∑ z ∈ g.Zset l G ρ σ a, ‖d z‖ ^ 2 *
        (muH l G ρ σ g.base.H (toTotal ϕ) *
          (if Good l G ρ σ g.base (toTotal ϕ) ∧ ¬ Good l G ρ σ (g.ext l G a z) (toTotal ϕ)
            then 1 else 0)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [diff_eq ρ σ a g hI z, Finset.mul_sum]
  rw [hR]
  apply Finset.sum_congr rfl
  intro ϕ _
  by_cases h1 : Good l G ρ σ g.base (toTotal ϕ)
  · rw [if_pos h1, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h2 : Good l G ρ σ (g.ext l G a z) (toTotal ϕ)
    · simp [h1, h2]
    · simp only [h1, h2, not_false_eq_true, and_self, if_true]
      ring
  · rw [if_neg h1]
    symm
    apply Finset.sum_eq_zero
    intro z _
    simp [h1]

lemma part2 {n : ℕ} (hn : Even n) (h16 : 16 ≤ n) {G : WeldedInstance n} (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) {W : Type*}
    (a : QReg n × W) (g : AGroup (n / 2) G) (hI : g.IsTypeI_III) (d₀ : ℂ) (d : AVal → ℂ)
    (hval : ∀ z ∈ g.Zset (n / 2) G ρ σ a, ValidDesc (n / 2) G ρ σ (numSteps q) (g.ext (n / 2) G a z)) :
    ∑ z ∈ g.Zset (n / 2) G ρ σ a,
        ‖d z‖ ^ 2 * (pDesc (n / 2) G ρ σ g.base - pDesc (n / 2) G ρ σ (g.ext (n / 2) G a z)) ≤
      deltaT n (numSteps q) * (‖d₀‖ ^ 2 + ∑ z ∈ g.Zset (n / 2) G ρ σ a, ‖d z‖ ^ 2) := by
  have hδ : 0 ≤ deltaT n (numSteps q) := by unfold deltaT; positivity
  have hz : ∀ z ∈ g.Zset (n / 2) G ρ σ a,
      pDesc (n / 2) G ρ σ g.base - pDesc (n / 2) G ρ σ (g.ext (n / 2) G a z) ≤
        deltaT n (numSteps q) := by
    intro z hz
    rw [diff_eq ρ σ a g hI z]
    have h1 := lemma_4_16 n hn h16 G hG ρ hρ σ q hq h61 (g.ext (n / 2) G a z) (hval z hz)
    unfold probMu at h1
    rw [ext_H a g hI z] at h1
    refine le_trans (Finset.sum_le_sum (fun ϕ _ => ?_)) h1
    apply mul_le_mul_of_nonneg_left _ (muH_nonneg G ρ σ _ _)
    split_ifs with h2 h3 <;> first | exact le_rfl | exact zero_le_one | (exfalso; exact h3 h2.2)
  calc ∑ z ∈ g.Zset (n / 2) G ρ σ a,
        ‖d z‖ ^ 2 * (pDesc (n / 2) G ρ σ g.base - pDesc (n / 2) G ρ σ (g.ext (n / 2) G a z))
      ≤ ∑ z ∈ g.Zset (n / 2) G ρ σ a, ‖d z‖ ^ 2 * deltaT n (numSteps q) :=
        Finset.sum_le_sum (fun z hz' => mul_le_mul_of_nonneg_left (hz z hz') (sq_nonneg _))
    _ = deltaT n (numSteps q) * ∑ z ∈ g.Zset (n / 2) G ρ σ a, ‖d z‖ ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
    _ ≤ deltaT n (numSteps q) * (‖d₀‖ ^ 2 + ∑ z ∈ g.Zset (n / 2) G ρ σ a, ‖d z‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hδ
        linarith [sq_nonneg ‖d₀‖]

/-! ### Validity of the extensions -/

lemma valid_insertP {l : ℕ} {G : WeldedInstance n} (ρ : Fin 3 × Edge × Edge) (σ : Bool) (T : ℕ)
    (D : Desc l G) (hD : ValidDesc l G ρ σ T D) (hT : D.size ≤ T) (x : PLoc) (y : ℕ)
    (hx : x ∉ D.domP) (hy : y ∉ D.imP) (hyM : y ≤ labelBound n)
    (hxL : InLocs n (rootOf (n := n) ρ σ) D.H x) :
    ValidDesc l G ρ σ T { D with P := insert (x, y) D.P } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hD
  have hxP : ∀ p ∈ D.P, p.1 ≠ x := fun p hp h => hx (Finset.mem_image.mpr ⟨p, hp, h⟩)
  have hyP : ∀ p ∈ D.P, p.2 ≠ y := fun p hp h => hy (Finset.mem_image.mpr ⟨p, hp, h⟩)
  have hnot : (x, y) ∉ D.P := fun h => hxP _ h rfl
  refine ⟨h1, ?_, ?_, ?_, ?_, h6, h7, h8, ?_⟩
  · intro p hp p' hp' he
    rw [Finset.mem_insert] at hp hp'
    rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
    · rfl
    · exact absurd he.symm (hxP _ hp')
    · exact absurd he (hxP _ hp)
    · exact h2 p hp p' hp' he
  · intro p hp p' hp' he
    rw [Finset.mem_insert] at hp hp'
    rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
    · rfl
    · exact absurd he.symm (hyP _ hp')
    · exact absurd he (hyP _ hp)
    · exact h3 p hp p' hp' he
  · intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact ⟨hyM, hxL⟩
    · exact h4 p hp
  · exact Finset.mem_insert_of_mem h5
  · unfold Desc.size at hT ⊢
    simp only
    rw [Finset.card_insert_of_notMem hnot]
    omega

lemma outSrc_eq {l : ℕ} {G : WeldedInstance n} (D : Desc l G) (u x : ℕ)
    (hmem : (Sum.inl u, x) ∈ D.P) (hinj : ∀ p ∈ D.P, ∀ p' ∈ D.P, p.2 = p'.2 → p = p') :
    D.outSrc x = some u := by
  have hpre : D.outPre x = {u} := by
    ext u'
    simp only [Desc.outPre, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, hu'⟩
      split_ifs at hu' with hpx
      · have := hinj p hp _ hmem hpx
        subst this
        simpa using hu'
      · simp at hu'
    · rintro rfl
      exact ⟨_, hmem, by simp⟩
  unfold Desc.outSrc
  rw [hpre, Finset.toList_singleton]
  rfl

lemma addPair_size_le {s : ℕ} (I : InjDb s) (x y : Fin s) : (I.addPair x y).size ≤ I.size + 1 := by
  by_cases hc : I x = none ∧ I.symm y = none
  · unfold InjDb.size
    have hsub : (Finset.univ.filter fun v => ((I.addPair x y) v).isSome) ⊆
        insert x (Finset.univ.filter fun v => (I v).isSome) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [addPair_apply I x y hc.1 hc.2] at hv
      rw [Finset.mem_insert, Finset.mem_filter]
      by_cases hvx : v = x
      · exact Or.inl hvx
      · rw [if_neg hvx] at hv; exact Or.inr ⟨Finset.mem_univ _, hv⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · rw [addPair_of_not I x y hc]; omega

lemma edgeSize_addRec {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) : edgeSize (addRec C b e f) ≤ edgeSize C + 1 := by
  unfold edgeSize
  have h : ∀ b', ((addRec C b e f) b').size ≤ (C b').size + (if b' = b then 1 else 0) := by
    intro b'
    unfold addRec
    by_cases hb : b' = b
    · subst hb
      rw [Function.update_self, if_pos rfl]
      exact addPair_size_le _ _ _
    · rw [Function.update_of_ne hb, if_neg hb]; omega
  calc ∑ b', ((addRec C b e f) b').size ≤ ∑ b', ((C b').size + (if b' = b then 1 else 0)) :=
        Finset.sum_le_sum (fun b' _ => h b')
    _ = ∑ b', (C b').size + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

lemma recs_addRec_sub {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) : recs (addRec C b e f) ⊆ insert (e.1, f.1) (recs C) := by
  intro θ hθ
  obtain ⟨b', i, j, hij, rfl⟩ := mem_recs_unpack _ θ hθ
  unfold addRec at hij
  by_cases hb : b' = b
  · subst hb
    rw [Function.update_self] at hij
    by_cases hc : C b' (edgeIdx l G b' e) = none ∧ (C b').symm (edgeIdx l G b' f) = none
    · rw [addPair_apply _ _ _ hc.1 hc.2] at hij
      by_cases hi : i = edgeIdx l G b' e
      · rw [if_pos hi] at hij
        obtain rfl := Option.some_injective _ hij
        rw [Finset.mem_insert]
        left
        rw [hi]
        simp
      · rw [if_neg hi] at hij
        exact Finset.mem_insert_of_mem (mem_recs_pack C b' i j hij)
    · rw [addPair_of_not _ _ _ hc] at hij
      exact Finset.mem_insert_of_mem (mem_recs_pack C b' i j hij)
  · rw [Function.update_of_ne hb] at hij
    exact Finset.mem_insert_of_mem (mem_recs_pack C b' i j hij)

lemma not_reach_isolated (Gr : SimpleGraph ℕ) (u w : ℕ) (hw : ∀ x, ¬ Gr.Adj w x) (hne : u ≠ w) :
    ¬ Gr.Reachable u w := by
  intro h
  obtain ⟨p⟩ := h.symm
  cases p with
  | nil => exact hne rfl
  | cons hadj _ => exact hw _ hadj

lemma graphOf_insert_le (E : Finset (Sym2 ℕ)) (u w : ℕ) :
    graphOf (insert s(u, w) E) ≤ graphOf E ⊔ SimpleGraph.edge u w := by
  intro x y hxy
  unfold graphOf at hxy ⊢
  rw [SimpleGraph.fromEdgeSet_adj] at hxy
  obtain ⟨h1, h2⟩ := hxy
  rw [Finset.coe_insert, Set.mem_insert_iff] at h1
  rcases h1 with h1 | h1
  · right
    rw [SimpleGraph.edge_adj]
    refine ⟨?_, h2⟩
    rcases Sym2.eq_iff.mp h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨e1, e2⟩
    · exact Or.inr ⟨e1, e2⟩
  · left
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨h1, h2⟩

lemma root_mem_suppOut {l : ℕ} {G : WeldedInstance n} (D : Desc l G) (ρ : Fin 3 × Edge × Edge)
    (σ : Bool) : rootOf (n := n) ρ σ ∈ D.suppOut ρ := by
  unfold Desc.suppOut suppOf
  rw [Finset.mem_union]
  right
  rw [Finset.mem_biUnion]
  refine ⟨(ρ.2.1, ρ.2.2), Finset.mem_insert_self _ _, ?_⟩
  unfold rootOf
  split_ifs <;> simp

lemma endpoint_mem_suppOut {l : ℕ} {G : WeldedInstance n} (D : Desc l G) (ρ : Fin 3 × Edge × Edge)
    (θ : Edge × Edge) (hθ : θ ∈ D.outRecs ρ) :
    θ.1.tail ∈ D.suppOut ρ ∧ θ.2.head n ∈ D.suppOut ρ := by
  unfold Desc.suppOut suppOf
  constructor <;> (rw [Finset.mem_union]; right; rw [Finset.mem_biUnion]; exact ⟨θ, hθ, by simp⟩)

lemma valid_ext {l : ℕ} {G : WeldedInstance n} {W : Type*} (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (T : ℕ) (V : Prim) (a : QReg n × W) (j : ℕ) (hjT : j ≤ T) (g : AGroup l G)
    (hg : IsGroup l G ρ σ T V a j g) (hI : g.IsTypeI_III) (z : AVal)
    (hz : z ∈ g.Zset l G ρ σ a) : ValidDesc l G ρ σ T (g.ext l G a z) := by
  cases g with
  | inv D =>
    obtain ⟨hD, hsz, _, hq0, hqM, hqP⟩ := hg
    simp only [AGroup.Zset, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range] at hz
    rcases hz with ⟨u, ⟨hu1, hu2, hu3⟩, rfl⟩ | ⟨τ, ⟨hτ1, hτ2⟩, rfl⟩
    · exact valid_insertP ρ σ T D hD (by simp only [AGroup.base] at hsz; omega) (Sum.inl u)
        (qLab a) hu3 hqP hqM ⟨by omega, hu2⟩
    · exact valid_insertP ρ σ T D hD (by simp only [AGroup.base] at hsz; omega) (Sum.inr τ)
        (qLab a) hτ2 hqP hqM hτ1
  | forw D w =>
    obtain ⟨hD, hsz, _, hwL, hwP, _⟩ := hg
    simp only [AGroup.Zset, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hz
    obtain ⟨z', ⟨⟨_, hz2⟩, hz3⟩, rfl⟩ := hz
    exact valid_insertP ρ σ T D hD (by simp only [AGroup.base] at hsz; omega) w z' hwP hz3 hz2 hwL
  | outE D =>
    obtain ⟨hD, hsz, _, u, hur, hmem, hq0, b, h, isTail, hperm, hrecs⟩ := hg
    simp only [AGroup.base] at hD hsz
    have hsrc : D.outSrc (qLab a) = some u := outSrc_eq D u _ hmem hD.2.2.1
    simp only [AGroup.Zset, hsrc, hperm, Finset.mem_image, Finset.mem_filter] at hz
    obtain ⟨z', ⟨hz'c, hzrec, hzsupp, _⟩, rfl⟩ := hz
    simp only [AGroup.ext, hsrc, hperm, dif_pos hz'c]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hD
    obtain ⟨heA, htd, hinc⟩ := permData_spec G u (qCol a) b h isTail hperm
    -- the queried vertex is in the outside support
    have hu0 : u ≠ 0 := by
      intro hu
      rw [hu] at hmem
      have := h2 _ hmem _ h5 rfl
      exact hq0 (by simpa using congrArg Prod.snd this)
    have hu_supp : u ∈ D.suppOut ρ := by
      unfold Desc.suppOut suppOf
      rw [Finset.mem_union]
      left
      rw [Finset.mem_filter]
      constructor
      · unfold Desc.domLout
        rw [Finset.mem_biUnion]
        exact ⟨_, hmem, by simp [hu0]⟩
      · unfold Vperm
        rw [Finset.mem_biUnion]
        refine ⟨b, Finset.mem_univ _, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨h.1, h.2, ?_⟩
        rcases hinc with hi | hi <;> simp [hi]
    have hroot := root_mem_suppOut D ρ σ
    set w' := if isTail then z'.head n else z'.tail with hw'
    have hw'_supp : w' ∉ D.suppOut ρ := hzsupp
    have huw : u ≠ w' := fun h => hw'_supp (h ▸ hu_supp)
    have hrw : rootOf (n := n) ρ σ ≠ w' := fun h => hw'_supp (h ▸ hroot)
    have hρrec : (ρ.2.1, ρ.2.2) ∈ D.outRecs ρ := Finset.mem_insert_self _ _
    -- the new record and the new logical edge
    set θn : Edge × Edge := if isTail then (h.1, z') else (z', h.1) with hθn
    have hsub : recs (if isTail then addRec D.Cout b h ⟨z', hz'c⟩ else addRec D.Cout b ⟨z', hz'c⟩ h)
        ⊆ insert θn (recs D.Cout) := by
      rw [hθn]
      split_ifs
      · exact recs_addRec_sub _ _ _ _
      · exact recs_addRec_sub _ _ _ _
    have hnew : (θn.1.tail = u ∧ θn.2.head n = w') ∨ (θn.1.tail = w' ∧ θn.2.head n = u) := by
      rw [hθn, hw']
      cases isTail with
      | true =>
        left
        have : u = h.1.tail := by simpa using htd
        exact ⟨this.symm, rfl⟩
      | false =>
        right
        have hut : u ≠ h.1.tail := by simpa using htd
        have huh : u = h.1.head n := hinc.resolve_left hut
        exact ⟨rfl, huh.symm⟩
    have hnewρ : θn.1 ≠ ρ.2.1 ∧ θn.2 ≠ ρ.2.2 := by
      have hr := hrecs _ hρrec
      have hz1 := (hzrec _ hρrec).1
      have hz2 := (hzrec _ hρrec).2
      rw [hθn]
      cases isTail with
      | true =>
        simp only [if_true] at hr ⊢
        exact ⟨fun e => hr e.symm, fun e => hz2 e.symm⟩
      | false =>
        simp only [Bool.false_eq_true, if_false] at hr ⊢
        exact ⟨fun e => hz1 e.symm, fun e => hr e.symm⟩
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_⟩
    · intro θ hθ
      rcases Finset.mem_insert.mp (hsub hθ) with rfl | hθ'
      · rcases hnew with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]; exact ⟨fun e => hur e.symm, hrw⟩
        · rw [e1, e2]; exact ⟨hrw, fun e => hur e.symm⟩
      · exact h6 θ hθ'
    · intro θ hθ
      rcases Finset.mem_insert.mp (hsub hθ) with rfl | hθ'
      · exact hnewρ
      · exact h7 θ hθ'
    · -- acyclicity: a pendant edge is added at the fresh endpoint `w'`
      have hsubR : Desc.outRecs { D with Cout := (if isTail then addRec D.Cout b h ⟨z', hz'c⟩
          else addRec D.Cout b ⟨z', hz'c⟩ h) } ρ ⊆ insert θn (D.outRecs ρ) := by
        intro θ hθ
        unfold Desc.outRecs at hθ ⊢
        simp only at hθ
        rcases Finset.mem_insert.mp hθ with rfl | hθ'
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp (hsub hθ') with rfl | hθ''
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hθ'')
      have hlog : logEdgesOf n (Desc.outRecs { D with Cout := (if isTail then
          addRec D.Cout b h ⟨z', hz'c⟩ else addRec D.Cout b ⟨z', hz'c⟩ h) } ρ) ⊆
          insert s(θn.1.tail, θn.2.head n) (logEdgesOf n (D.outRecs ρ)) := by
        unfold logEdgesOf
        refine (Finset.image_subset_image hsubR).trans ?_
        rw [Finset.image_insert]
      have hiso : ∀ x, ¬ (graphOf (logEdgesOf n (D.outRecs ρ))).Adj w' x := by
        intro x hx
        unfold graphOf at hx
        rw [SimpleGraph.fromEdgeSet_adj] at hx
        obtain ⟨hx1, _⟩ := hx
        unfold logEdgesOf at hx1
        rw [Finset.coe_image, Set.mem_image] at hx1
        obtain ⟨θ, hθ, hθe⟩ := hx1
        have hend := endpoint_mem_suppOut D ρ θ hθ
        rcases Sym2.eq_iff.mp hθe with ⟨e1, _⟩ | ⟨_, e2⟩
        · exact hw'_supp (e1 ▸ hend.1)
        · exact hw'_supp (e2 ▸ hend.2)
      have hnr : ¬ (graphOf (logEdgesOf n (D.outRecs ρ))).Reachable u w' :=
        not_reach_isolated _ u w' hiso huw
      apply SimpleGraph.IsAcyclic.anti _ (show (graphOf (logEdgesOf n (D.outRecs ρ)) ⊔
        SimpleGraph.edge θn.1.tail (θn.2.head n)).IsAcyclic from ?_)
      · refine le_trans ?_ (graphOf_insert_le _ _ _)
        unfold graphOf
        exact SimpleGraph.fromEdgeSet_mono (by exact_mod_cast hlog)
      · rcases hnew with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
          exact SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hnr h8
        · rw [e1, e2]
          exact SimpleGraph.IsAcyclic.sup_edge_of_not_reachable (fun hr => hnr hr.symm) h8
    · unfold Desc.size at h9 hsz ⊢
      simp only
      have hes : edgeSize (if isTail then addRec D.Cout b h ⟨z', hz'c⟩
          else addRec D.Cout b ⟨z', hz'c⟩ h) ≤ edgeSize D.Cout + 1 := by
        split_ifs
        · exact edgeSize_addRec _ _ _ _
        · exact edgeSize_addRec _ _ _ _
      omega
  | inE D τ => exact absurd hI (by simp [AGroup.IsTypeI_III])

end O421

/-- **Observation 4.21** (Good weight; Miloschewsky–Podder, arXiv:2609.20651v1, Observation 4.21, p. 38). Fix some
vector `|d⟩ = d_⊥|⊥⟩ + Σ_{z ∈ 𝒵} d_z |z⟩` whose coefficients are independent of `ϕ`. Then
`Σ_{ϕ : G_{D_⊥}(ϕ) = 1} µ_H(ϕ) ‖(1 − Π_ϕ)|d⟩‖² = Σ_{z ∈ 𝒵} |d_z|² (p_{D_⊥} − p_{D_z}) ≤ δ ‖|d⟩‖²` (91).

**Formalization Note.** For an assignment group `b ∈ B_{V,a,j}` of type (i), (ii) or (iii) (`j ∈ [0, T]`), in
the orthonormal basis `{|⊥⟩, |z⟩ : z ∈ 𝒵}`; by (88), `‖(1 − Π_ϕ)|d⟩‖² = Σ_{z ∈ 𝒵 : G_{D_z}(ϕ) = 0} |d_z|²` and
`‖|d⟩‖² = |d_⊥|² + Σ_{z ∈ 𝒵} |d_z|²`. Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem solution (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (a : QReg n × W) (V : Prim) (j : ℕ) (hj : j ≤ (numSteps q))
    (g : AGroup (n / 2) G) (hg : IsGroup (n / 2) G ρ σ (numSteps q) V a j g) (hI : g.IsTypeI_III)
    (d₀ : ℂ) (d : AVal → ℂ) :
    (∑ ϕ : PhiH n g.base.H, if Good (n / 2) G ρ σ g.base (toTotal ϕ) then
        muH (n / 2) G ρ σ g.base.H (toTotal ϕ) *
          ∑ z ∈ (g.Zset (n / 2) G ρ σ a).filter
              (fun z => ¬ Good (n / 2) G ρ σ (g.ext (n / 2) G a z) (toTotal ϕ)), ‖d z‖ ^ 2
      else 0) =
      ∑ z ∈ g.Zset (n / 2) G ρ σ a,
        ‖d z‖ ^ 2 * (pDesc (n / 2) G ρ σ g.base - pDesc (n / 2) G ρ σ (g.ext (n / 2) G a z)) ∧
    ∑ z ∈ g.Zset (n / 2) G ρ σ a,
        ‖d z‖ ^ 2 * (pDesc (n / 2) G ρ σ g.base - pDesc (n / 2) G ρ σ (g.ext (n / 2) G a z)) ≤
      deltaT n (numSteps q) * (‖d₀‖ ^ 2 + ∑ z ∈ g.Zset (n / 2) G ρ σ a, ‖d z‖ ^ 2) := by
  refine ⟨O421.part1 ρ σ a g hI d, ?_⟩
  exact O421.part2 hn h16 hG ρ hρ σ q hq h61 a g hI d₀ d
    (fun z hz => O421.valid_ext ρ σ (numSteps q) V a j hj g hg hI z hz)
