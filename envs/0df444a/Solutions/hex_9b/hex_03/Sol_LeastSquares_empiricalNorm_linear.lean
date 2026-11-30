-- Prove2me | solution 1 for LeastSquares.empiricalNorm_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:18:56.016416+00:00
-- url     : https://prove2.me/submissions/3d40e29d-7a3f-4a4f-a3eb-12213b2fbb81

import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Theorems.hex_c4.hex_0c.Thm_LeastSquares_empiricalNorm_linear_sq
import Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)) =
    (n : ℝ)⁻¹.sqrt * ‖designMatrixMul x θ‖ := by
  have h := empiricalNorm_linear_sq x θ
  have hn_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hnorm_nonneg : 0 ≤ ‖designMatrixMul x θ‖ := norm_nonneg _
  rw [← Real.sqrt_sq (empiricalNorm_nonneg n _), h]
  rw [Real.sqrt_mul hn_nonneg, Real.sqrt_sq hnorm_nonneg]
end LeastSquares
