-- Prove2me | solution 1 for LeastSquares.zero_mem_l1LocalizedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:22:14.778993+00:00
-- url     : https://prove2.me/submissions/7aa80ccf-7e5e-45f0-a7b7-88e61bd5afe5

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_95.hex_2d.Thm_LeastSquares_zero_mem_l1ShiftedClass
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (d : ℕ) {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) (hδ : 0 ≤ δ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (0 : (EuclideanSpace ℝ (Fin d)) → ℝ) ∈ l1LocalizedBall d R δ θ_star x := by
  constructor
  · exact zero_mem_l1ShiftedClass hθ_star
  · simp only [Pi.zero_apply]
    calc empiricalNorm n (fun _ => 0) = 0 := empiricalNorm_zero n
      _ ≤ δ := hδ
end LeastSquares
