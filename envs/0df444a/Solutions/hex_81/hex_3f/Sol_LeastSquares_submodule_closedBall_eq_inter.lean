-- Prove2me | solution 1 for LeastSquares.submodule_closedBall_eq_inter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:57:11.904282+00:00
-- url     : https://prove2.me/submissions/58845eb7-c858-4a28-9c94-be0cb0e04adc

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply


attribute [local simp] LeastSquares.euclideanToEmpirical_empiricalToEuclidean
attribute [local simp] LeastSquares.empiricalToEuclidean_euclideanToEmpirical

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    V.subtypeL '' (Metric.closedBall (0 : V) r) =
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ V := by
  ext v
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, Set.mem_inter_iff,
             SetLike.mem_coe]
  constructor
  · rintro ⟨u, hu, rfl⟩
    constructor
    · -- ‖V.subtypeL u‖ ≤ r
      have : ‖V.subtypeL u‖ = ‖u‖ := by
        simp only [Submodule.subtypeL_apply, Submodule.coe_norm]
      rw [this]
      exact hu
    · exact u.2
  · intro ⟨hball, hmem⟩
    use ⟨v, hmem⟩
    constructor
    · -- ‖⟨v, hmem⟩‖ ≤ r
      simp only [Submodule.coe_norm]
      exact hball
    · simp only [Submodule.subtypeL_apply]
end LeastSquares
