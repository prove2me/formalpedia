-- Prove2me | solution 1 for SymBoolFunc.omega_decay
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:54:36.113322+00:00
-- url     : https://prove2.me/submissions/00493d30-4fb2-417e-a856-feed7fed3b76

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Theorems.hex_49.hex_73.Thm_SymBoolFunc_model_space_tail

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem rationalCoeff_convolution (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (m : ℕ) :
    ∑ i ∈ range (m + 1), D.coeff i * rationalCoeff N D (m - i) = N.coeff m := by
  have hD' : PowerSeries.constantCoeff (D : PowerSeries ℂ) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have h : (D : PowerSeries ℂ) * ((N : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹) = N := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hD', mul_one]
  have := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at this
  simpa [rationalCoeff, Polynomial.coeff_coe] using this

/-- Two sequences with the same convolution against `D`, `D(0) ≠ 0`, are equal. -/
theorem eq_of_convolution_eq (D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (a b : ℕ → ℂ)
    (h : ∀ m, ∑ i ∈ range (m + 1), D.coeff i * a (m - i) =
      ∑ i ∈ range (m + 1), D.coeff i * b (m - i)) : a = b := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := h m
    rw [sum_range_succ', sum_range_succ'] at hm
    have hrest : ∑ i ∈ range m, D.coeff (i + 1) * a (m - (i + 1)) =
        ∑ i ∈ range m, D.coeff (i + 1) * b (m - (i + 1)) := by
      apply sum_congr rfl; intro i hi
      rw [ih (m - (i + 1)) (by have := mem_range.mp hi; omega)]
    rw [hrest, Nat.sub_zero] at hm
    have := add_left_cancel hm
    exact mul_left_cancel₀ hD this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric MeasureTheory
open scoped ComplexConjugate

theorem kernel_ne_zero {a z : ℂ} (h : ‖a‖ * ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h0
  have : conj a * z = 1 := by linear_combination -h0
  have h1 := congrArg norm this
  rw [norm_mul, Complex.norm_conj, norm_one] at h1
  linarith

theorem natDegree_modelDen_le {K : ℕ} (a : Fin K → ℂ) : (modelDen a).natDegree ≤ K := by
  rw [modelDen]
  refine (natDegree_prod_le _ _).trans ((sum_le_sum fun j _ ↦ ?_).trans
    (show ∑ _j : Fin K, 1 ≤ K by simp))
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans (by simp)

theorem eval_modelDen_ne {K : ℕ} {a : Fin K → ℂ} {r q : ℝ} (ha : ∀ j, ‖a j‖ ≤ q)
    (hrq : r * q < 1) {z : ℂ} (hz : ‖z‖ ≤ r) : (modelDen a).eval z ≠ 0 := by
  rw [modelDen, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  apply kernel_ne_zero
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have hq : 0 ≤ q := (norm_nonneg _).trans (ha j)
  calc ‖a j‖ * ‖z‖ ≤ q * r := mul_le_mul (ha j) hz (norm_nonneg _) hq
    _ < 1 := by linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem aeval_sequenceShift_eq_range (P : ℂ[X]) {K : ℕ} (hP : P.natDegree ≤ K) (y : ℤ → ℂ)
    (k : ℤ) : aeval sequenceShift P y k = ∑ i ∈ range (K + 1), P.coeff i * y (k + i) := by
  rw [aeval_sequenceShift_apply, sum_over_range' P (fun _ ↦ mul_zero _) (K + 1) (by omega)]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

/-- A solution of `𝒟₁(S) ω = 0` bounded by `M` on `1, …, B` decays to the left:
`|ω_k| ≤ M √(2B) 4^K q^{(B-k)/2}` for `k ≤ B`, when `16^K q^B ≤ 1/2`. -/
theorem omega_decay__sol {K : ℕ} {q : ℝ} (hq : 1 / 4 ≤ q) (hq1 : q < 1) (a : Fin K → ℂ)
    (haq : ∀ j, ‖a j‖ ≤ q) {ω : ℤ → ℂ} (hω : TwoSidedPolynomialRecurrence ω (modelDen a))
    {B : ℕ} {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k : ℤ, 1 ≤ k → k ≤ B → ‖ω k‖ ≤ M)
    (h₃ : 16 ^ K * q ^ B ≤ 1 / 2) (k : ℤ) (hk : k ≤ B) :
    ‖ω k‖ ≤ M * Real.sqrt (2 * B) * 4 ^ K * Real.sqrt q ^ (B - k).toNat := by
  set D := modelDen a with hD
  have hq0 : 0 < q := by linarith
  have hDdeg : D.natDegree ≤ K := natDegree_modelDen_le a
  have hD0 : D.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact eval_modelDen_ne haq (r := 0) (by linarith) (by simp)
  -- the reversed sequence and its generating function
  set x : ℕ → ℂ := fun j ↦ ω (B - j) with hx
  set cv : ℕ → ℂ := fun m ↦ ∑ i ∈ range (m + 1), D.coeff i * x (m - i) with hcv
  set ρ₁ : ℂ[X] := ∑ m ∈ range K, C (cv m) * X ^ m with hρ₁
  have hρcoeff : ∀ m, ρ₁.coeff m = if m < K then cv m else 0 := by
    intro m; rw [hρ₁, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
    rw [sum_ite_eq]; simp [mem_range]
  have hρdeg : ρ₁.degree < K := by
    rw [hρ₁]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe K)).mpr fun m hm ↦ ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (mem_range.mp hm))
  have hxf : ∀ j, x j = rationalCoeff ρ₁ D j := by
    have := eq_of_convolution_eq D hD0 x (rationalCoeff ρ₁ D) (fun m ↦ by
      rw [rationalCoeff_convolution ρ₁ D hD0 m, hρcoeff]
      split_ifs with hmK
      · rfl
      · -- the recurrence
        have hrec := congrFun ((twoSidedPolynomialRecurrence_iff_aeval).mp hω) ((B : ℤ) - m)
        rw [aeval_sequenceShift_eq_range D hDdeg, Pi.zero_apply] at hrec
        rw [← hrec]
        have h1 : ∑ i ∈ range (m + 1), D.coeff i * x (m - i) =
            ∑ i ∈ range (K + 1), D.coeff i * x (m - i) := by
          symm; apply sum_subset (range_subset_range.mpr (by omega))
          intro i hi hni
          rw [mem_range] at hi hni
          rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        rw [h1]
        apply sum_congr rfl; intro i hi
        have hi' := mem_range.mp hi
        rw [hx]; simp only
        congr 2; omega)
    exact fun j ↦ congrFun this j
  obtain ⟨hsw, hs, hw, htail⟩ := model_space_tail hq hq1 a haq ρ₁ hρdeg
  set f := fun j ↦ rationalCoeff ρ₁ D j with hf
  have hnn : ∀ j, 0 ≤ ‖f j‖ ^ 2 := fun j ↦ sq_nonneg _
  -- `‖f‖² ≤ 2B M²`
  have hfull : ∑' j, ‖f j‖ ^ 2 ≤ 2 * B * M ^ 2 := by
    have hsplit := hs.sum_add_tsum_nat_add B
    have h1 : ∑ j ∈ range B, ‖f j‖ ^ 2 ≤ B * M ^ 2 := by
      calc ∑ j ∈ range B, ‖f j‖ ^ 2 ≤ ∑ _j ∈ range B, M ^ 2 := by
            apply sum_le_sum; intro j hj
            have hj' := mem_range.mp hj
            rw [hf]; simp only; rw [← hxf j, hx]; simp only
            exact pow_le_pow_left₀ (norm_nonneg _) (hbd _ (by omega) (by omega)) 2
        _ = B * M ^ 2 := by simp
    have h2 := htail B
    have h3 : 0 ≤ ∑' j, ‖f j‖ ^ 2 := tsum_nonneg hnn
    rw [← hsplit] at h2 ⊢
    nlinarith
  -- the pointwise decay
  set j := (B - k).toNat with hj
  have hkj : k = B - j := by omega
  have hxj : ω k = f j := by rw [hkj, hf]; simp only; rw [← hxf j]
  have hpt : ‖f j‖ ^ 2 * q⁻¹ ^ j ≤ 16 ^ K * ∑' i, ‖f i‖ ^ 2 :=
    (hsw.le_tsum j (fun i _ ↦ by positivity)).trans hw
  have hqj : 0 < q⁻¹ ^ j := by positivity
  have hsq : ‖f j‖ ^ 2 ≤ (M * Real.sqrt (2 * B) * 4 ^ K * Real.sqrt q ^ j) ^ 2 := by
    have e : (M * Real.sqrt (2 * B) * 4 ^ K * Real.sqrt q ^ j) ^ 2 =
        2 * B * M ^ 2 * 16 ^ K * q ^ j := by
      have e1 : (Real.sqrt q ^ j) ^ 2 = q ^ j := by
        rw [← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt hq0.le]
      have e2 : ((4 : ℝ) ^ K) ^ 2 = 16 ^ K := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), e1, e2]
      ring
    rw [e]
    have h1 : ‖f j‖ ^ 2 ≤ 16 ^ K * (∑' i, ‖f i‖ ^ 2) * q ^ j := by
      have := mul_le_mul_of_nonneg_right hpt (pow_pos hq0 j).le
      rwa [mul_assoc, ← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow, mul_one] at this
    calc ‖f j‖ ^ 2 ≤ 16 ^ K * (∑' i, ‖f i‖ ^ 2) * q ^ j := h1
      _ ≤ 16 ^ K * (2 * B * M ^ 2) * q ^ j := by gcongr
      _ = _ := by ring
  rw [hxj]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.omega_decay__sol := @SymBoolFunc.omega_decay__sol
