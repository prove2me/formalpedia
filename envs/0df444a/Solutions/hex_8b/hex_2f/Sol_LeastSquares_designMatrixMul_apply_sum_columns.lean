-- Prove2me | solution 1 for LeastSquares.designMatrixMul_apply_sum_columns
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:18:57.62848+00:00
-- url     : https://prove2.me/submissions/a3b9d497-6cc6-4f0d-ad79-79a0a91b75a8

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Theorems.hex_29.hex_f4.Thm_LeastSquares_designMatrixColumn_apply
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_cc.hex_cf.Thm_LeastSquares_designMatrixMul_apply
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
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (designMatrixMul x θ) i = ∑ j, θ j * (designMatrixColumn x j) i := by
  rw [designMatrixMul_apply]
  have h_inner : ∀ a b : ℝ, inner ℝ a b = a * b := by
    intro a b
    change b * star a = a * b
    simp [mul_comm]
  simp [PiLp.inner_apply, designMatrixColumn_apply, mul_comm]
end LeastSquares
