-- Prove2me | solution 1 for LeastSquares.innerProductProcess_diff_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:19:51.524641+00:00
-- url     : https://prove2.me/submissions/8cd084b4-b0a7-46b9-b485-300ac4f7be86

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_55.hex_f1.Thm_LeastSquares_innerProductProcess_sub
import Theorems.hex_75.hex_e1.Thm_GaussianMeasure_integrable_eval_stdGaussianPi


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (v₁ v₂ : EmpiricalSpace n) :
    Integrable (fun w => innerProductProcess n v₁ w - innerProductProcess n v₂ w)
      (stdGaussianPi n) := by
  have h_eq : ∀ w, innerProductProcess n v₁ w - innerProductProcess n v₂ w =
      innerProductProcess n (v₁ - v₂) w := innerProductProcess_sub n v₁ v₂
  simp_rw [h_eq]
  unfold innerProductProcess
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  -- ∫ wᵢ * (v₁ - v₂)ᵢ dμ: linear in wᵢ, which has finite second moment
  apply Integrable.mul_const
  exact integrable_eval_stdGaussianPi i
end LeastSquares
