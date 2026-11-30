-- Prove2me | solution 1 for LeastSquares.l1LocalizedBallImage_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:18:46.286959+00:00
-- url     : https://prove2.me/submissions/1d808c17-7c13-4169-95ce-6a37d446be4e

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Theorems.hex_d2.hex_5f.Thm_LeastSquares_l1EmpiricalImage_dist_zero

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {d : ℕ} {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} :
    l1EmpiricalImage x '' (l1LocalizedBall d R δ θ_star x) ⊆
    Metric.closedBall (0 : EmpiricalSpace n) δ := by
  intro v ⟨h, hh, hv⟩
  rw [Metric.mem_closedBall, ← hv, l1EmpiricalImage_dist_zero]
  exact hh.2
end LeastSquares
