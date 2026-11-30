-- Prove2me | solution 1 for LeastSquares.shiftedClass_eq_self_of_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:19:57.681511+00:00
-- url     : https://prove2.me/submissions/9e938388-1f6f-43b0-bd32-4abc5b509c6a

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
import Theorems.hex_ef.hex_3e.Thm_LeastSquares_add_mem_linearPredictorClass
import Theorems.hex_d5.hex_6d.Thm_LeastSquares_sub_mem_linearPredictorClass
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
theorem _root_.solution {f_star : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf_star : f_star ∈ linearPredictorClass d) :
    shiftedClass (linearPredictorClass d) f_star = linearPredictorClass d := by
  ext g
  constructor
  · -- g ∈ shiftedClass → g ∈ linearPredictorClass
    intro ⟨f, hf, hfg⟩
    rw [hfg]
    exact sub_mem_linearPredictorClass hf hf_star
  · -- g ∈ linearPredictorClass → g ∈ shiftedClass
    intro hg
    use g + f_star
    constructor
    · exact add_mem_linearPredictorClass hg hf_star
    · ext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
end LeastSquares
