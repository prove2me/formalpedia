-- Prove2me | solution 1 for LeastSquares.neg_mem_l1PredictorClass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:17:20.467387+00:00
-- url     : https://prove2.me/submissions/02552885-5a84-4127-a31d-a8b2e2ee08e9

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Theorems.hex_54.hex_da.Thm_LeastSquares_l1norm_neg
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
theorem _root_.solution {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ}
    (hf : f ∈ l1PredictorClass d R) :
    -f ∈ l1PredictorClass d R := by
  obtain ⟨θ, hθ_norm, hθ_eq⟩ := hf
  use -θ
  constructor
  · rw [l1norm_neg]; exact hθ_norm
  · ext x
    simp only [Pi.neg_apply, hθ_eq, inner_neg_left]
end LeastSquares
