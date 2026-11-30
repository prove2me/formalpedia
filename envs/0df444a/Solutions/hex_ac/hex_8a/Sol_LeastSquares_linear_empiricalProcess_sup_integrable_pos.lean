-- Prove2me | solution 1 for LeastSquares.linear_empiricalProcess_sup_integrable_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:26:18.792968+00:00
-- url     : https://prove2.me/submissions/4ef5fd45-e0ab-4850-958c-96e807313c56

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
import Theorems.hex_0f.hex_be.Thm_LeastSquares_linear_empiricalProcess_sup_integrable_of_transform
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set GaussianMeasure
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun w => ⨆ g ∈ localizedBall (linearPredictorClass d) δ x,
      empiricalProcess n x g w) (stdGaussianPi n) :=
  linear_empiricalProcess_sup_integrable_of_transform hn x hδ id (by simp) le_abs_self continuous_id
end LeastSquares
