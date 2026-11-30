-- Prove2me | solution 1 for LeastSquares.mem_euclideanLocalizedBall_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:24:24.009331+00:00
-- url     : https://prove2.me/submissions/ca08e1da-ea33-431e-afe4-15ccd7294493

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
theorem _root_.solution (_hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ euclideanLocalizedBall n d δ x ↔
    ∃ θ : EuclideanSpace ℝ (Fin d), v = designMatrixMul x θ ∧ ‖v‖ ≤ δ * Real.sqrt n := by
  unfold euclideanLocalizedBall euclideanBallOrigin designMatrixRange
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Set.mem_range]
  constructor
  · rintro ⟨hball, θ, rfl⟩
    exact ⟨θ, rfl, hball⟩
  · rintro ⟨θ, rfl, hball⟩
    exact ⟨hball, θ, rfl⟩
end LeastSquares
