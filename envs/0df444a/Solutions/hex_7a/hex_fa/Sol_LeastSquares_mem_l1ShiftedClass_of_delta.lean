-- Prove2me | solution 1 for LeastSquares.mem_l1ShiftedClass_of_delta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:21:46.750585+00:00
-- url     : https://prove2.me/submissions/11762a42-7dba-46df-ba44-1bfa82959928

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {Δ : EuclideanSpace ℝ (Fin d)}
    (hsum : l1norm (θ_star + Δ) ≤ R) :
    (fun x => @inner ℝ _ _ Δ x) ∈ l1ShiftedClass d R θ_star := by
  use θ_star + Δ
  constructor
  · exact hsum
  · ext x
    simp only [add_sub_cancel_left]
end LeastSquares
