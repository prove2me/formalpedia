-- Prove2me | solution 1 for LeastSquares.designMatrixMul_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:24:30.741969+00:00
-- url     : https://prove2.me/submissions/1a6a4db6-da9b-4e4b-9b9b-f74c8675e9f0

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    designMatrixMul x θ ∈ designMatrixRange n d x := by
  unfold designMatrixRange
  exact ⟨θ, rfl⟩
end LeastSquares
