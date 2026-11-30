-- Prove2me | solution 1 for LeastSquares.maureyPMF_variance_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:19:19.690556+00:00
-- url     : https://prove2.me/submissions/3fbad4eb-f95d-44f6-a501-705f4ee84ef2

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
import Theorems.hex_39.hex_75.Thm_LeastSquares_empColumn_apply
import Theorems.hex_ee.hex_5c.Thm_LeastSquares_maureyVec_some
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_f9.hex_ce.Thm_LeastSquares_designMatrixColumn_norm_sq
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (hθ : l1norm θ ≤ R)
    (hcol : columnNormBound x) (hn : 0 < n) :
    ∫ o, ∑ i : Fin n, (maureyVec x R o i)^2 ∂(maureyPMF θ R hθ).toMeasure ≤ R * l1norm θ := by
  classical
  rw [PMF.integral_eq_sum, Fintype.sum_option]
  simp only [maureyVec_none, sq, smul_eq_mul]
  have hzero_term : (maureyPMF θ R hθ none).toReal * ∑ i : Fin n, (0 : EmpiricalSpace n) i * (0 : EmpiricalSpace n) i = 0 := by
    have h0 : ∀ i : Fin n, (0 : EmpiricalSpace n) i = 0 := fun _ => rfl
    simp only [h0, mul_zero, Finset.sum_const_zero, mul_zero]
  rw [hzero_term, zero_add]
  rw [Fintype.sum_prod_type]
  -- Each term in the sum
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ne : Real.sqrt n ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (le_of_lt hn_pos)
  -- Compute the sum
  have hsum_eq : ∑ j : Fin d, ∑ b : Bool,
      (maureyPMF θ R hθ (some (j, b))).toReal *
        (∑ i : Fin n, (maureyVec x R (some (j, b)) i) * (maureyVec x R (some (j, b)) i)) =
      ∑ j : Fin d, (‖θ j‖ / R) * (R^2 / n * ∑ i : Fin n, ((x i) j)^2) := by
    congr 1
    ext j
    simp only [Fintype.sum_bool, maureyPMF, PMF.ofFintype_apply, maureyVec_some,
      scaledSignedColumn, empColumn_apply]
    by_cases hj : 0 ≤ θ j
    · simp only [hj, decide_true, ↓reduceIte, ENNReal.toReal_ofReal
        (div_nonneg (norm_nonneg _) (le_of_lt hR)),
        Bool.false_eq_true, ENNReal.toReal_zero, zero_mul, add_zero]
      congr 1
      -- Goal: ∑ i, (R/√n * x_ij)² = R²/n * ∑ i, x_ij²
      have heach : ∀ i : Fin n, R / Real.sqrt n * (x i).ofLp j * (R / Real.sqrt n * (x i).ofLp j) =
                R^2 / n * ((x i).ofLp j)^2 := fun i => by
        rw [← sq, mul_pow, div_pow, hsqrt_sq]
      simp only [mul_one, heach, ← Finset.mul_sum]
    · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte,
        Bool.true_eq_false, ENNReal.toReal_zero, zero_mul, zero_add,
        ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) (le_of_lt hR))]
      congr 1
      have heach : ∀ i : Fin n, -(R / Real.sqrt n) * (x i).ofLp j * (-(R / Real.sqrt n) * (x i).ofLp j) =
                R^2 / n * ((x i).ofLp j)^2 := fun i => by
        have hterm : -(R / Real.sqrt n) * (x i).ofLp j = -(R / Real.sqrt n * (x i).ofLp j) := neg_mul _ _
        rw [hterm, neg_mul_neg, ← sq, mul_pow, div_pow, hsqrt_sq]
      simp only [mul_neg_one, neg_div]
      simp only [heach, ← Finset.mul_sum]
  rw [hsum_eq]
  -- Use column norm bound: ∑ i, (x_i)_j² = ‖X_j‖² ≤ n
  have hcol_sq : ∀ j : Fin d, ∑ i : Fin n, ((x i) j)^2 ≤ n := fun j => by
    have h := hcol j
    rw [← designMatrixColumn_norm_sq]
    have hnorm_nonneg : 0 ≤ ‖designMatrixColumn x j‖ := norm_nonneg _
    have hsqrt_nonneg : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    have hsq_le : ‖designMatrixColumn x j‖^2 ≤ (Real.sqrt n)^2 :=
      sq_le_sq' (by linarith) h
    rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq_le
    exact hsq_le
  calc ∑ j : Fin d, (‖θ j‖ / R) * (R^2 / n * ∑ i : Fin n, ((x i) j)^2)
      ≤ ∑ j : Fin d, (‖θ j‖ / R) * (R^2 / n * n) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left
        · apply mul_le_mul_of_nonneg_left (hcol_sq j)
          exact div_nonneg (sq_nonneg R) (Nat.cast_nonneg n)
        · exact div_nonneg (norm_nonneg _) (le_of_lt hR)
    _ = ∑ j : Fin d, ‖θ j‖ * R := by
        congr 1
        ext j
        have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        have hR_ne : R ≠ 0 := ne_of_gt hR
        field_simp
    _ = R * l1norm θ := by
        rw [l1norm, Finset.mul_sum]
        congr 1
        ext j
        ring
end LeastSquares
