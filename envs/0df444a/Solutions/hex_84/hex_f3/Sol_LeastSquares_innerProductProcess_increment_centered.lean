-- Prove2me | solution 1 for LeastSquares.innerProductProcess_increment_centered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:19:59.435808+00:00
-- url     : https://prove2.me/submissions/19eb8371-b586-4e55-be8c-76b0a8c6c550

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_55.hex_f1.Thm_LeastSquares_innerProductProcess_sub
import Theorems.hex_75.hex_e1.Thm_GaussianMeasure_integrable_eval_stdGaussianPi
import Theorems.hex_27.hex_05.Thm_GaussianMeasure_integral_eval_stdGaussianPi


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (v₁ v₂ : EmpiricalSpace n) :
    ∫ w, (innerProductProcess n v₁ w - innerProductProcess n v₂ w) ∂(stdGaussianPi n) = 0 := by
  have h_eq : ∀ w, innerProductProcess n v₁ w - innerProductProcess n v₂ w =
      innerProductProcess n (v₁ - v₂) w := innerProductProcess_sub n v₁ v₂
  simp_rw [h_eq]
  unfold innerProductProcess
  rw [integral_const_mul]
  have h : ∫ w, ∑ i, w i * (v₁ - v₂) i ∂(stdGaussianPi n) = 0 := by
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro i _
      rw [integral_mul_const]
      have h_eval_zero := integral_eval_stdGaussianPi i
      rw [h_eval_zero, zero_mul]
    · intro i _
      apply Integrable.mul_const
      exact integrable_eval_stdGaussianPi i
  rw [h, mul_zero]
end LeastSquares
