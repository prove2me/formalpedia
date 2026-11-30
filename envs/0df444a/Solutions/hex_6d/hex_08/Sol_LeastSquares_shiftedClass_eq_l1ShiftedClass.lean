-- Prove2me | solution 1 for LeastSquares.shiftedClass_eq_l1ShiftedClass
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:21:44.527446+00:00
-- url     : https://prove2.me/submissions/b952704d-e827-45f0-b36a-bb96517299f3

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
theorem _root_.solution {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)} :
    shiftedClass (l1PredictorClass d R) (fun x => @inner ℝ _ _ θ_star x) =
    l1ShiftedClass d R θ_star := by
  ext h
  constructor
  · -- h ∈ shiftedClass → h ∈ l1ShiftedClass
    intro ⟨f, hf_mem, hf_eq⟩
    obtain ⟨θ, hθ_norm, hθ_eq⟩ := hf_mem
    use θ
    constructor
    · exact hθ_norm
    · rw [hf_eq, hθ_eq]
      ext x
      simp only [Pi.sub_apply, inner_sub_left]
  · -- h ∈ l1ShiftedClass → h ∈ shiftedClass
    intro ⟨θ, hθ_norm, hθ_eq⟩
    use fun x => @inner ℝ _ _ θ x
    constructor
    · exact ⟨θ, hθ_norm, rfl⟩
    · rw [hθ_eq]
      ext x
      simp only [Pi.sub_apply, inner_sub_left]
end LeastSquares
