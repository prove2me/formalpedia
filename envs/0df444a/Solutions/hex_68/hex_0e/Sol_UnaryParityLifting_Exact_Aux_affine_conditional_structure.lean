-- Prove2me | solution 1 for UnaryParityLifting.Exact.Aux.affine_conditional_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:50.529993+00:00
-- url     : https://prove2.me/submissions/b173df19-7a34-4747-a8e4-5f1a452aea2c

import Mathlib
import Definitions.hex_d0.hex_d2.Def_UnaryParityLifting_Exact_partialAssignments
import Definitions.hex_81.hex_39.Def_UnaryParityLifting_Exact_affineIndicators
import Definitions.hex_d3.hex_82.Def_FourierEntropyApprox_fourierCoeff

open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

namespace ACSAux
open UnaryParityLifting.Exact

/-! ## Characters on ZMod 2 -/

def e (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma zmod2_ne_zero (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  rcases zmod2_cases a with h' | h'
  · exact absurd h' h
  · exact h'

lemma zmod2_add_eq_zero (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_one : e 1 = -1 := by simp [e]

lemma e_add (a b : ZMod 2) : e (a + b) = e a * e b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [e] <;> decide

lemma e_mul_self (a : ZMod 2) : e a * e a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [e]

lemma abs_e (a : ZMod 2) : |e a| = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [e]

lemma e_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, e_add, ih]

lemma univ_zmod2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ a, f a = f 0 + f 1 := by
  rw [univ_zmod2, Finset.sum_pair (by decide)]

/-! ## Fourier analysis on the vector space `V → ZMod 2` -/

section Vec
variable {V : Type} [Fintype V] [DecidableEq V]

def dot (w y : V → ZMod 2) : ZMod 2 := ∑ v, w v * y v

lemma dot_add_right (w y y' : V → ZMod 2) : dot w (y + y') = dot w y + dot w y' := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_add_left (w w' y : V → ZMod 2) : dot (w + w') y = dot w y + dot w' y := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_sub_right (w y y' : V → ZMod 2) : dot w (y - y') = dot w y - dot w y' := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma e_dot (w y : V → ZMod 2) : e (dot w y) = ∏ v, e (w v * y v) := e_sum _ _

lemma sum_e_dot (u : V → ZMod 2) :
    ∑ w : V → ZMod 2, e (dot w u) = if u = 0 then (2 : ℝ) ^ Fintype.card V else 0 := by
  simp_rw [e_dot]
  rw [← Fintype.prod_sum (fun v (a : ZMod 2) => e (a * u v))]
  have hfac : ∀ v, ∑ a : ZMod 2, e (a * u v) = if u v = 0 then 2 else 0 := by
    intro v
    rw [sum_zmod2]
    rcases zmod2_cases (u v) with h | h <;> rw [h] <;> simp [e] <;> norm_num
  simp_rw [hfac]
  split_ifs with hu
  · subst hu; simp [Finset.prod_const, Finset.card_univ]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hu
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simpa using hv)

lemma fourier_inversion_vec (F : (V → ZMod 2) → ℝ) (y : V → ZMod 2) :
    F y = ∑ w, ((2 : ℝ) ^ Fintype.card V)⁻¹ * (∑ y', F y' * e (dot w y')) * e (dot w y) := by
  have key : ∀ y', ∑ w : V → ZMod 2, e (dot w y') * e (dot w y) =
      if y' = y then (2 : ℝ) ^ Fintype.card V else 0 := by
    intro y'
    simp_rw [← e_add, ← dot_add_right]
    rw [sum_e_dot]
    have : (y' + y = 0) ↔ y' = y := by
      constructor
      · intro h; funext v; exact (zmod2_add_eq_zero _ _).1 (congrFun h v)
      · intro h; funext v; exact (zmod2_add_eq_zero _ _).2 (congrFun h v)
    simp only [this]
  have : (∑ w, ((2 : ℝ) ^ Fintype.card V)⁻¹ * (∑ y', F y' * e (dot w y')) * e (dot w y)) =
      ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ y', F y' * ∑ w : V → ZMod 2, e (dot w y') * e (dot w y) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [this]
  simp_rw [key]
  simp [Finset.sum_ite_eq']
  field_simp

end Vec

/-! ## The indicator of an affine subspace -/

section Aff
variable {V : Type} [Fintype V] [DecidableEq V] (A : AffineSubspace (ZMod 2) (V → ZMod 2))

open Classical in
noncomputable def indA (y : V → ZMod 2) : ℝ := if y ∈ A then 1 else 0

noncomputable def cA (w : V → ZMod 2) : ℝ :=
  ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ y, indA A y * e (dot w y)

noncomputable def PA : ℝ := ∑ y, indA A y

open Classical in
noncomputable def LA : Finset (V → ZMod 2) :=
  Finset.univ.filter (fun w => ∀ y ∈ A, ∀ y' ∈ A, dot w y = dot w y')

lemma indA_nonneg (y : V → ZMod 2) : 0 ≤ indA A y := by
  unfold indA; split_ifs <;> norm_num

lemma indA_le_one (y : V → ZMod 2) : indA A y ≤ 1 := by
  unfold indA; split_ifs <;> norm_num

lemma zero_mem_LA : (0 : V → ZMod 2) ∈ LA A := by
  classical
  simp only [LA, Finset.mem_filter, Finset.mem_univ, true_and]
  intro y _ y' _
  simp [dot]

lemma add_mem_LA : ∀ a ∈ LA A, ∀ b ∈ LA A, a + b ∈ LA A := by
  classical
  intro a ha b hb
  simp only [LA, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
  intro y hy y' hy'
  rw [dot_add_left, dot_add_left, ha y hy y' hy', hb y hy y' hy']

lemma sum_ind_e_eq_zero (w : V → ZMod 2) (hw : w ∉ LA A) :
    ∑ y, indA A y * e (dot w y) = 0 := by
  classical
  simp only [LA, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  push Not at hw
  obtain ⟨y0, h0, y1, h1, hne⟩ := hw
  set d : V → ZMod 2 := y0 - y1 with hd_def
  have hd : d ∈ A.direction := by
    have := AffineSubspace.vsub_mem_direction h0 h1
    simpa [vsub_eq_sub] using this
  have hwd : dot w d = 1 := by
    apply zmod2_ne_zero
    rw [hd_def, dot_sub_right]
    exact sub_ne_zero.mpr hne
  have hS : ∑ y, indA A y * e (dot w y) = ∑ y, indA A (y + d) * e (dot w (y + d)) :=
    (Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)).symm
  have hterm : ∀ y, indA A (y + d) * e (dot w (y + d)) = - (indA A y * e (dot w y)) := by
    intro y
    have hmem : y + d ∈ A ↔ y ∈ A := by
      have := AffineSubspace.vadd_mem_iff_mem_of_mem_direction (p := y) hd
      simpa [vadd_eq_add, add_comm] using this
    rw [dot_add_right, e_add, hwd, e_one]
    simp only [indA, hmem]
    ring
  simp_rw [hterm, Finset.sum_neg_distrib] at hS
  linarith

lemma sum_ind_e_of_mem (w : V → ZMod 2) (hw : w ∈ LA A) (a : V → ZMod 2) (ha : a ∈ A) :
    ∑ y, indA A y * e (dot w y) = e (dot w a) * PA A := by
  classical
  simp only [LA, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  unfold PA
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  by_cases hy : y ∈ A
  · rw [hw y hy a ha]; ring
  · simp [indA, hy]

lemma abs_cA_le (w : V → ZMod 2) : |cA A w| ≤ ((2 : ℝ) ^ Fintype.card V)⁻¹ * PA A := by
  unfold cA PA
  rw [abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun y _ => ?_)))
  rw [abs_mul, abs_e, mul_one, abs_of_nonneg (indA_nonneg A y)]

lemma cA_eq_zero (w : V → ZMod 2) (hw : w ∉ LA A) : cA A w = 0 := by
  unfold cA; rw [sum_ind_e_eq_zero A w hw, mul_zero]

lemma PA_nonneg : 0 ≤ PA A := Finset.sum_nonneg (fun y _ => indA_nonneg A y)

lemma card_LA_mul_PA_le : ((LA A).card : ℝ) * PA A ≤ (2 : ℝ) ^ Fintype.card V := by
  classical
  by_cases hne : ∃ a, a ∈ A
  · obtain ⟨a, ha⟩ := hne
    have hinv := fourier_inversion_vec (indA A) a
    have h1 : indA A a = 1 := by simp [indA, ha]
    rw [h1] at hinv
    have hterm : ∀ w, ((2 : ℝ) ^ Fintype.card V)⁻¹ * (∑ y', indA A y' * e (dot w y')) * e (dot w a)
        = if w ∈ LA A then ((2 : ℝ) ^ Fintype.card V)⁻¹ * PA A else 0 := by
      intro w
      split_ifs with hw
      · rw [sum_ind_e_of_mem A w hw a ha]
        have := e_mul_self (dot w a)
        calc ((2 : ℝ) ^ Fintype.card V)⁻¹ * (e (dot w a) * PA A) * e (dot w a)
            = ((2 : ℝ) ^ Fintype.card V)⁻¹ * PA A * (e (dot w a) * e (dot w a)) := by ring
          _ = _ := by rw [this, mul_one]
      · rw [sum_ind_e_eq_zero A w hw]; ring
    simp_rw [hterm] at hinv
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] at hinv
    have h2 : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
    have : ((LA A).card : ℝ) * PA A = (2 : ℝ) ^ Fintype.card V := by
      field_simp at hinv
      linarith
    exact this.le
  · push Not at hne
    have : PA A = 0 := Finset.sum_eq_zero (fun y _ => by simp [indA, hne y])
    rw [this, mul_zero]; positivity

end Aff

/-! ## Spectral norm lemmas on the cube `Fin n → Bool` -/

section Spec
open FourierEntropyApprox

lemma fourierCoeff_real {n : ℕ} (f : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff f S = ((2 : ℝ) ^ n)⁻¹ * ∑ x, f x * walsh S x := by
  simp [FourierEntropyApprox.fourierCoeff, FourierEntropyApprox.avg]

lemma spectralNorm_real {n : ℕ} (f : Cube n → ℝ) :
    spectralNorm f = ∑ S : Finset (Fin n), |fourierCoeff f S| := by
  simp [FourierEntropyApprox.spectralNorm, Real.norm_eq_abs]

lemma spec_comb {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Cube n → ℝ) :
    spectralNorm (fun z => ∑ i ∈ s, c i * f i z) ≤ ∑ i ∈ s, |c i| * spectralNorm (f i) := by
  have hlin : ∀ S, fourierCoeff (fun z => ∑ i ∈ s, c i * f i z) S =
      ∑ i ∈ s, c i * fourierCoeff (f i) S := by
    intro S
    simp only [fourierCoeff_real, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [spectralNorm_real]
  simp_rw [hlin, spectralNorm_real, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun S _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun i _ => by rw [abs_mul])

lemma abs_half_sum_diff (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(a + b) / 2| + |(a - b) / 2| ≤ 1 := by
  rw [abs_le] at ha hb
  rcases abs_cases ((a + b) / 2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases ((a - b) / 2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith

lemma spec_prod {n : ℕ} (f : Fin n → Bool → ℝ) (hf : ∀ i b, |f i b| ≤ 1) :
    spectralNorm (fun z : Cube n => ∏ i, f i (z i)) ≤ 1 := by
  classical
  have hcoef : ∀ S : Finset (Fin n), fourierCoeff (fun z : Cube n => ∏ i, f i (z i)) S =
      ∏ i, (if i ∈ S then (f i false - f i true) / 2 else (f i false + f i true) / 2) := by
    intro S
    rw [fourierCoeff_real]
    have hw : ∀ x : Cube n, walsh S x = ∏ i, (if i ∈ S then spin (x i) else 1) := by
      intro x
      rw [Finset.prod_ite_mem, Finset.univ_inter]
      rfl
    simp_rw [hw, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (b : Bool) => f i b * if i ∈ S then spin b else 1)]
    have h2 : ((2 : ℝ) ^ n)⁻¹ = ∏ _i : Fin n, (1 / 2 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fintype.sum_bool]
    split_ifs <;> simp [spin] <;> ring
  rw [spectralNorm_real]
  simp_rw [hcoef, Finset.abs_prod]
  have hsplit : ∀ S : Finset (Fin n), (∏ i, |if i ∈ S then (f i false - f i true) / 2
        else (f i false + f i true) / 2|) =
      (∏ i ∈ S, |(f i false - f i true) / 2|) * ∏ i ∈ Sᶜ, |(f i false + f i true) / 2| := by
    intro S
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · exact Finset.prod_congr rfl (fun i hi => by rw [if_pos hi])
    · exact Finset.prod_congr rfl (fun i hi => by rw [if_neg (Finset.mem_compl.mp hi)])
  simp_rw [hsplit]
  rw [← Fintype.prod_add]
  refine Finset.prod_le_one (fun i _ => by positivity) (fun i _ => ?_)
  have := abs_half_sum_diff (f i false) (f i true) (hf i false) (hf i true)
  linarith

end Spec

/-! ## Completion weights as coordinatewise products -/

section Weights

noncomputable def cp1 : Option Bool → Bool → ℝ
  | none, _ => 1 / 2
  | some b, c => if c = b then 1 else 0

lemma cp1_nonneg (o : Option Bool) (c : Bool) : 0 ≤ cp1 o c := by
  cases o with
  | none => simp [cp1]
  | some b => simp only [cp1]; split_ifs <;> norm_num

lemma sum_cp1 (o : Option Bool) : ∑ c, cp1 o c = 1 := by
  cases o with
  | none => simp [cp1, Fintype.sum_bool]
  | some b => cases b <;> simp [cp1, Fintype.sum_bool]

lemma completionProbability_eq_prod {m : ℕ} (τ : PartialAssignment m) (x : Fin m → Bool) :
    completionProbability τ x = ∏ j, cp1 (τ j) (x j) := by
  classical
  unfold completionProbability
  split_ifs with h
  · have hfac : ∀ j, cp1 (τ j) (x j) = if τ j = none then 1 / 2 else 1 := by
      intro j
      cases hτ : τ j with
      | none => simp [cp1]
      | some b => simp [cp1, h j b hτ]
    simp_rw [hfac]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, one_div, inv_pow]
  · push Not at h
    obtain ⟨j, b, hj, hne⟩ := h
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    simp [cp1, hj, hne]

noncomputable def kk (o : Option Bool) (a : ZMod 2) : ℝ :=
  ∑ c : Bool, cp1 o c * e (a * fieldBit c)

lemma kk_zero (o : Option Bool) : kk o 0 = 1 := by
  simp only [kk, zero_mul, e_zero, mul_one]; exact sum_cp1 o

lemma kk_none (a : ZMod 2) (ha : a ≠ 0) : kk none a = 0 := by
  rw [zmod2_ne_zero a ha]
  simp [kk, cp1, Fintype.sum_bool, fieldBit, e]

lemma abs_kk_le (o : Option Bool) (a : ZMod 2) : |kk o a| ≤ 1 := by
  rcases zmod2_cases a with rfl | rfl
  · rw [kk_zero]; simp
  · cases o with
    | none => rw [kk_none 1 (by decide)]; simp
    | some b => cases b <;> simp [kk, cp1, Fintype.sum_bool, fieldBit, e]

lemma sum_prod_bool {V : Type} [Fintype V] [DecidableEq V] (g : V → Bool → ℝ) :
    ∑ X : V → Bool, ∏ v, g v (X v) = ∏ v, ∑ c, g v c :=
  (Fintype.prod_sum g).symm

end Weights

/-! ## The conditional probability `h_σ` -/

section Cond
variable {m N : ℕ} (A : AffineSubspace (ZMod 2) ((Fin N × Fin m) → ZMod 2))
  (σ : Fin N → SamplerPair m)

def oo (z : Fin N → Bool) (v : Fin N × Fin m) : Option Bool :=
  selectPartial (σ v.1) (z v.1) v.2

noncomputable def GG (z : Fin N → Bool) (w : Fin N × Fin m → ZMod 2) : ℝ :=
  ∏ v, kk (oo σ z v) (w v)

lemma weight_eq (z : Fin N → Bool) (X : Fin N × Fin m → Bool) :
    (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) =
      ∏ v, cp1 (oo σ z v) (X v) := by
  simp_rw [completionProbability_eq_prod]
  rw [Fintype.prod_prod_type]
  rfl

lemma weight_nonneg (z : Fin N → Bool) (X : Fin N × Fin m → Bool) :
    0 ≤ ∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j)) := by
  rw [weight_eq]
  exact Finset.prod_nonneg (fun v _ => cp1_nonneg _ _)

lemma weight_sum (z : Fin N → Bool) :
    ∑ X : Fin N × Fin m → Bool,
      (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) = 1 := by
  simp_rw [weight_eq]
  rw [sum_prod_bool (fun v c => cp1 (oo σ z v) c)]
  simp_rw [sum_cp1]
  simp

lemma affineIndicator_eq (X : Fin N × Fin m → Bool) :
    affineIndicator A X = indA A (fun v => fieldBit (X v)) := by
  classical
  unfold affineIndicator indA
  congr 1

lemma h_eq_sum_G (z : Fin N → Bool) :
    (∑ X : Fin N × Fin m → Bool,
      (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) *
        affineIndicator A X) = ∑ w, cA A w * GG σ z w := by
  have hX : ∀ X : Fin N × Fin m → Bool, affineIndicator A X =
      ∑ w, cA A w * e (dot w (fun v => fieldBit (X v))) := by
    intro X
    rw [affineIndicator_eq, fourier_inversion_vec (indA A) (fun v => fieldBit (X v))]
    rfl
  simp_rw [hX, weight_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have : ∀ X : Fin N × Fin m → Bool, (∏ v, cp1 (oo σ z v) (X v)) *
      (cA A w * e (dot w (fun v => fieldBit (X v)))) =
      cA A w * ∏ v, (cp1 (oo σ z v) (X v) * e (w v * fieldBit (X v))) := by
    intro X
    rw [e_dot, Finset.prod_mul_distrib]; ring
  simp_rw [this]
  rw [← Finset.mul_sum, sum_prod_bool (fun v c => cp1 (oo σ z v) c * e (w v * fieldBit c))]
  rfl

end Cond

section Final
variable {m N : ℕ} (σ : Fin N → SamplerPair m)

lemma GG_eq_zero (hσ : ∀ i j, (σ i).1 j = none ↔ (σ i).2 j = none) (z : Fin N → Bool)
    (w : Fin N × Fin m → ZMod 2) (hw : ¬ ∀ i j, (σ i).1 j = none → w (i, j) = 0) :
    GG σ z w = 0 := by
  push Not at hw
  obtain ⟨i, j, hstar, hne⟩ := hw
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) ?_
  have : oo σ z (i, j) = none := by
    simp only [oo, selectPartial]
    split_ifs
    · exact (hσ i j).1 hstar
    · exact hstar
  rw [this, kk_none _ hne]

lemma GG_congr (z z' : Fin N → Bool) (w : Fin N × Fin m → ZMod 2)
    (h : ∀ i, (∃ j, w (i, j) ≠ 0) → z i = z' i) : GG σ z w = GG σ z' w := by
  refine Finset.prod_congr rfl (fun v _ => ?_)
  by_cases hv : w v = 0
  · rw [hv, kk_zero, kk_zero]
  · have : z v.1 = z' v.1 := h v.1 ⟨v.2, by simpa using hv⟩
    simp only [oo, this]

lemma spec_GG (w : Fin N × Fin m → ZMod 2) :
    FourierEntropyApprox.spectralNorm (fun z => GG σ z w) ≤ 1 := by
  let F : Fin N → Bool → ℝ := fun i b => ∏ j, kk (selectPartial (σ i) b j) (w (i, j))
  have hF : ∀ i b, |F i b| ≤ 1 := by
    intro i b
    simp only [F]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => abs_kk_le _ _)
  have : (fun z => GG σ z w) = fun z : Fin N → Bool => ∏ i, F i (z i) := by
    funext z
    simp only [GG, F]
    rw [Fintype.prod_prod_type]
    rfl
  rw [this]
  exact spec_prod F hF

end Final

end ACSAux

open UnaryParityLifting.Exact ACSAux in
theorem solution {m N : ℕ}
    (A : AffineSubspace (ZMod 2) ((Fin N × Fin m) → ZMod 2)) :
    ∃ L : Finset ((Fin N × Fin m) → ZMod 2), 0 ∈ L ∧ (∀ a ∈ L, ∀ b ∈ L, a + b ∈ L) ∧
      ∀ σ : Fin N → SamplerPair m, (∀ i j, (σ i).1 j = none ↔ (σ i).2 j = none) →
        (∀ z : Fin N → Bool, 0 ≤ (∑ X : Fin N × Fin m → Bool,
            (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) *
              affineIndicator A X) ∧
          (∑ X : Fin N × Fin m → Bool,
            (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) *
              affineIndicator A X) ≤ 1) ∧
        (∀ z z' : Fin N → Bool, (∀ i, (∃ w ∈ L, (∀ i' j, (σ i').1 j = none → w (i', j) = 0) ∧
              ∃ j, w (i, j) ≠ 0) → z i = z' i) →
          (∑ X : Fin N × Fin m → Bool,
            (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) *
              affineIndicator A X) =
          (∑ X : Fin N × Fin m → Bool,
            (∏ i, completionProbability (selectPartial (σ i) (z' i)) (fun j => X (i, j))) *
              affineIndicator A X)) ∧
        FourierEntropyApprox.spectralNorm (fun z => ∑ X : Fin N × Fin m → Bool,
            (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) *
              affineIndicator A X) * (L.card : ℝ) ≤
          ((L.filter (fun w => ∀ i j, (σ i).1 j = none → w (i, j) = 0)).card : ℝ) := by
  refine ⟨LA A, zero_mem_LA A, add_mem_LA A, fun σ hσ => ?_⟩
  -- restriction of the character expansion to `L_σ`
  have hres : ∀ z, (∑ X : Fin N × Fin m → Bool,
      (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) *
        affineIndicator A X) =
      ∑ w ∈ (LA A).filter (fun w => ∀ i j, (σ i).1 j = none → w (i, j) = 0),
        cA A w * GG σ z w := by
    intro z
    rw [h_eq_sum_G]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun w _ hw => ?_)
    rw [Finset.mem_filter, not_and_or] at hw
    rcases hw with hw | hw
    · rw [cA_eq_zero A w hw, zero_mul]
    · rw [GG_eq_zero σ hσ z w hw, mul_zero]
  refine ⟨fun z => ⟨?_, ?_⟩, fun z z' hzz => ?_, ?_⟩
  · exact Finset.sum_nonneg (fun X _ => mul_nonneg (weight_nonneg σ z X)
      (by rw [affineIndicator_eq]; exact indA_nonneg A _))
  · calc (∑ X : Fin N × Fin m → Bool,
          (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) *
            affineIndicator A X)
        ≤ ∑ X : Fin N × Fin m → Bool,
          (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) := by
          refine Finset.sum_le_sum (fun X _ => ?_)
          have h1 : affineIndicator A X ≤ 1 := by rw [affineIndicator_eq]; exact indA_le_one A _
          exact mul_le_of_le_one_right (weight_nonneg σ z X) h1
      _ = 1 := weight_sum σ z
  · rw [hres z, hres z']
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [GG_congr σ z z' w (fun i ⟨j, hj⟩ => hzz i ⟨w, (Finset.mem_filter.1 hw).1,
      (Finset.mem_filter.1 hw).2, j, hj⟩)]
  · set Ls := (LA A).filter (fun w => ∀ i j, (σ i).1 j = none → w (i, j) = 0) with hLs
    have hfun : (fun z => ∑ X : Fin N × Fin m → Bool,
        (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) *
          affineIndicator A X) = fun z => ∑ w ∈ Ls, cA A w * GG σ z w := funext hres
    rw [hfun]
    have hb : FourierEntropyApprox.spectralNorm (fun z => ∑ w ∈ Ls, cA A w * GG σ z w) ≤
        (Ls.card : ℝ) * (((2 : ℝ) ^ Fintype.card (Fin N × Fin m))⁻¹ * PA A) := by
      refine (spec_comb Ls (cA A) (fun w z => GG σ z w)).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun w _ => ?_)
      calc |cA A w| * FourierEntropyApprox.spectralNorm (fun z => GG σ z w)
          ≤ |cA A w| * 1 := mul_le_mul_of_nonneg_left (spec_GG σ w) (abs_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact abs_cA_le A w
    have hLP := card_LA_mul_PA_le A
    have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card (Fin N × Fin m) := by positivity
    have hP := PA_nonneg A
    calc FourierEntropyApprox.spectralNorm (fun z => ∑ w ∈ Ls, cA A w * GG σ z w) *
          ((LA A).card : ℝ)
        ≤ (Ls.card : ℝ) * (((2 : ℝ) ^ Fintype.card (Fin N × Fin m))⁻¹ * PA A) *
          ((LA A).card : ℝ) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (Ls.card : ℝ) * (((LA A).card : ℝ) * PA A / (2 : ℝ) ^ Fintype.card (Fin N × Fin m)) := by
          field_simp
      _ ≤ (Ls.card : ℝ) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one hpos]; exact hLP
      _ = _ := mul_one _
