-- Prove2me | solution 1 for LeastSquares.euclideanNorm_integrable_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:14:19.324619+00:00
-- url     : https://prove2.me/submissions/90c69a8d-e351-4381-a6cc-c161603d5688

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_53.hex_f4.Thm_LeastSquares_euclideanNorm_nonneg
import Theorems.hex_bc.hex_ee.Thm_GaussianMeasure_integrable_sq_eval_stdGaussianPi
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) :
    Integrable (fun w : Fin n → ℝ => euclideanNorm n w) (stdGaussianPi n) := by
  -- Strategy: √(∑ wᵢ²) ≤ 1 + ∑ wᵢ², and ∑ wᵢ² is integrable under Gaussian product measure
  -- First, the sum of squares is integrable (using integrable_sq_eval_stdGaussianPi)
  have h_sum_sq_int : Integrable (fun w : Fin n → ℝ => ∑ i, w i ^ 2) (stdGaussianPi n) := by
    apply integrable_finsetSum
    intro i _
    exact integrable_sq_eval_stdGaussianPi i
  -- Bound: √x ≤ 1 + x for x ≥ 0
  have h_sqrt_bound : ∀ x : ℝ, 0 ≤ x → Real.sqrt x ≤ 1 + x := by
    intro x hx
    by_cases hx1 : x ≤ 1
    · -- For x ≤ 1, √x ≤ 1 ≤ 1 + x
      calc Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
        _ ≤ 1 + x := by linarith
    · -- For x > 1, √x ≤ x ≤ 1 + x
      push Not at hx1
      calc Real.sqrt x ≤ x := by rw [Real.sqrt_le_left (by linarith : 0 ≤ x)]; nlinarith
        _ ≤ 1 + x := by linarith
  -- Apply integrability
  apply Integrable.mono' ((integrable_const (1 : ℝ)).add h_sum_sq_int)
  · -- AEStronglyMeasurable
    apply Measurable.aestronglyMeasurable
    apply Measurable.sqrt
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply i).pow_const 2
  · -- ae bound
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg n w)]
    unfold euclideanNorm
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, w i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    simp only [Pi.add_apply]
    exact h_sqrt_bound _ hsum_nonneg
end LeastSquares
