-- Prove2me | solution 1 for EqualPay.theorem_B_12
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:21:42.157792+00:00
-- url     : https://prove2.me/submissions/df434265-fdb2-42d3-9849-cff9be65721e

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_50.hex_c4.Def_EqualPay_BEST

set_option autoImplicit false

open EqualPay Finset

private noncomputable def sample (ε : ℝ) : Instance 2 3 where
  owner := ![0, 0, 1]
  f S := ∑ u ∈ S.biUnion (![{1,2}, {0,1}, {2,3}] : Fin 3 → Finset (Fin 4)),
    (![1/2, ε, ε, ε] : Fin 4 → ℝ) u
  c := ![ε, 1/2 + ε / 3, ε ^ 4]


private lemma splits (S : Finset (Fin 3)) : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨
    S = {0,1} ∨ S = {0,2} ∨ S = {1,2} ∨ S = {0,1,2} := by
  revert S
  decide

private lemma choices (ε : ℝ) (i : Fin 2) (T : Finset (Fin 3)) (h : T ⊆ (sample ε).actions i) :
    (i = 0 ∧ (T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0,1})) ∨ (i = 1 ∧ (T = ∅ ∨ T = {2})) := by
  change T ⊆ univ.filter (fun j => (![0,0,1] : Fin 3 → Fin 2) j = i) at h
  revert i T
  decide

private lemma parts (ε : ℝ) (X : Finset (Fin 3)) :
      (sample ε).part X 0 = (if 0 ∈ X then {0} else ∅) ∪ (if 1 ∈ X then {1} else ∅) ∧
      (sample ε).part X 1 = (if 2 ∈ X then {2} else ∅) ∧
      (sample ε).rest X 0 = (if 2 ∈ X then {2} else ∅) ∧
      (sample ε).rest X 1 = (if 0 ∈ X then {0} else ∅) ∪ (if 1 ∈ X then {1} else ∅) := by
    let o : Fin 3 → Fin 2 := ![0,0,1]
    change X.filter (fun j => o j = 0) = _ ∧ X.filter (fun j => o j = 1) = _ ∧
      X.filter (fun j => o j ≠ 0) = _ ∧ X.filter (fun j => o j ≠ 1) = _
    unfold o
    revert X
    decide


private lemma eqBound (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 8) (α : Fin 2 → ℝ) (hα : IsContract α)
    (heq : IsEqualPay α) (hsum : α 0 + α 1 ≤ 1) (S : Finset (Fin 3)) (hS : (sample ε).IsNE α S) :
    (sample ε).f S < 3 * ε := by
  have b := hS 0 {0} (by change {0} ⊆ univ.filter (fun j => (![0,0,1] : Fin 3 → Fin 2) j = 0); decide)
  have a := hS 0 ∅ (empty_subset _)
  have c := hS 1 ∅ (empty_subset _)
  have h0 := (hα 0).2
  have h1 := (hα 0).1
  have h2 : α 1 = 0 ∨ α 0 ≤ 1 / 2 := by
    by_cases hz : α 1 = 0
    · exact Or.inl hz
    right
    by_cases hx : α 0 = 0
    · linarith
    linarith [heq 0 1 hx hz]
  have h4 := pow_pos hε₀ 4
  have h3 := mul_le_mul_of_nonneg_right h0 hε₀.le
  rcases splits S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp +decide [parts, Instance.cost] at a b c <;>
    simp +decide [sample,
      Finset.sum_insert, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Finset.union_insert, Finset.union_singleton] at b a c ⊢ <;>
    first | linarith | (rcases h2 with h | h <;> nlinarith)


private lemma equilibria (ε : ℝ) (he : 0 < ε) (hu : ε < 1 / 8) :
    (sample ε).IsNE ![0,1] {2} ∧ (sample ε).IsNE ![1 - ε^2, ε^2] {1,2} := by
  have h2 : ε ^ 2 < (1 / 8) * ε := by nlinarith
  have h3 : ε ^ 3 < (1 / 8) * ε ^ 2 := by nlinarith [mul_lt_mul_of_pos_right hu (sq_pos_of_pos he)]
  have h4 : ε ^ 4 < ε ^ 3 := by nlinarith [mul_lt_mul_of_pos_right hu (pow_pos he 3), pow_pos he 3]
  have hs := sq_pos_of_pos he
  have ht := pow_pos he 3
  constructor <;> intro i D hD <;>
    rcases choices ε i D hD with ⟨rfl, rfl|rfl|rfl|rfl⟩ | ⟨rfl, rfl|rfl⟩ <;>
      simp +decide [parts, Instance.cost] <;>
      simp +decide [sample, Finset.sum_insert, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, Finset.union_insert, Finset.union_singleton] <;> linarith

private lemma coverageDiminishes {f : Finset (Fin 3) → ℝ} (hf : IsCoverage f) :
    Monotone f ∧ IsSubmodular f := by
  obtain ⟨K,w,h,hw,hdef⟩ := hf
  have hmono {S T : Finset (Fin 3)} (hst : S ⊆ T) : S.biUnion h ⊆ T.biUnion h := by
    intro j hj
    obtain ⟨i, hi, hj⟩ := mem_biUnion.mp hj
    exact mem_biUnion.mpr ⟨i, hst hi, hj⟩
  constructor
  · intro S T hst
    rw [hdef, hdef]
    exact sum_le_sum_of_subset_of_nonneg (hmono hst) (fun i _ _ => hw i)
  · intro S T a hst _
    rw [hdef, hdef, hdef, hdef, biUnion_insert, biUnion_insert]
    have hr (A : Finset (Fin K)) :
        (∑ j ∈ h a ∪ A, w j) - (∑ j ∈ A, w j) = (∑ j ∈ h a, w j) - ∑ j ∈ h a ∩ A, w j := by
      have hh : (∑ j ∈ h a ∪ A, w j) + (∑ j ∈ h a ∩ A, w j) = (∑ j ∈ h a, w j) + ∑ j ∈ A, w j := sum_union_inter
      linarith
    rw [hr, hr]
    exact sub_le_sub le_rfl (sum_le_sum_of_subset_of_nonneg (inter_subset_inter (Subset.refl _) (hmono hst))
      (fun i _ _ => hw i))

theorem solution (M : ℝ) (hM : 0 < M) :
    ∃ I : Instance 2 3, I.IsValid ∧ IsCoverage I.f ∧ IsSubmodular I.f ∧
      0 < I.OPTphiEq (fun _ S => I.f S) ∧ M * I.OPTphiEq (fun _ S => I.f S) ≤ I.OPTphiUnc (fun _ S => I.f S) := by
  let ε := 1 / (8 + 6 * M)
  have he : 0 < ε := by unfold ε; positivity
  have hu : ε < 1 / 8 := by
    unfold ε
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hscale : (8 + 6 * M) * ε = 1 := by unfold ε; field_simp
  let I := sample ε
  have hc : IsCoverage I.f := by
    refine ⟨4, ![1/2, ε, ε, ε], ![{1,2}, {0,1}, {2,3}], ?_, fun S => rfl⟩
    intro u
    fin_cases u <;> simp [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> linarith
  obtain ⟨hm, hs⟩ := coverageDiminishes hc
  have htop : ∀ S, I.f S ≤ 1 := by
    intro S
    rcases splits S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp +decide [I, sample, sum_insert, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail, union_insert, union_singleton] <;> linarith
  have hv : I.IsValid := by
    refine ⟨⟨?_, hm, by simp [I, sample]⟩, htop⟩
    intro j
    fin_cases j <;> simp [I, sample, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> positivity
  refine ⟨I, hv, hc, hs, ?_⟩
  obtain ⟨h1, h2⟩ := equilibria ε he hu
  have heq : IsEqualPay (![0,1] : Fin 2 → ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hir : IsIRContract (![0,1] : Fin 2 → ℝ) := by
    constructor
    · intro i
      fin_cases i <;> simp
    · simp [Fin.sum_univ_two]
  have hir' : IsIRContract (![1 - ε^2, ε^2] : Fin 2 → ℝ) := by
    constructor
    · intro i
      fin_cases i <;> simp [abs_of_pos he] <;> constructor <;> nlinarith
    · simp [Fin.sum_univ_two]
  let E := {v : ℝ | ∃ α S, IsIRContract α ∧ IsEqualPay α ∧ I.IsNE α S ∧ v = I.f S}
  let U := {v : ℝ | ∃ α S, IsIRContract α ∧ I.IsNE α S ∧ v = I.f S}
  have hE : I.f {2} ∈ E := ⟨_, _, hir, heq, h1, rfl⟩
  have hU : I.f {1,2} ∈ U := ⟨_, _, hir', h2, rfl⟩
  have hb : ∀ x ∈ E, x ≤ 3 * ε := by
    rintro x ⟨α, S, hα, hp, hn, rfl⟩
    exact (eqBound ε he hu α hα.1 hp (by simpa [Fin.sum_univ_two] using hα.2) S hn).le
  have bE : BddAbove E := ⟨3 * ε, hb⟩
  have bU : BddAbove U := ⟨1, by rintro x ⟨α, S, _, _, rfl⟩; exact htop S⟩
  change 0 < sSup E ∧ M * sSup E ≤ sSup U
  constructor
  · apply lt_of_lt_of_le _ (le_csSup bE hE)
    simp +decide [I, sample, sum_insert, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;> linarith
  · apply le_trans (mul_le_mul_of_nonneg_left (csSup_le ⟨_, hE⟩ hb) hM.le)
    apply le_trans _ (le_csSup bU hU)
    simp +decide [I, sample, sum_insert, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, union_insert, union_singleton] <;> linarith
