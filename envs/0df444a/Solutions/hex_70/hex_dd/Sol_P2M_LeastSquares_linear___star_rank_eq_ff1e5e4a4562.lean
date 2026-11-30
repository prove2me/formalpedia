-- Prove2me | solution 1 for P2M_LeastSquares_linear___star_rank_eq_ff1e5e4a4562
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:35:56.344192+00:00
-- url     : https://prove2.me/submissions/c2df27f6-dc10-4fc9-86f4-c0acaaf12ca6

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (σ : ℝ) (r n : ℕ) :
    linear_δ_star_rank σ r n = 192 * Real.sqrt 2 * σ * Real.sqrt r / Real.sqrt n := by
  unfold linear_δ_star_rank linear_C1
  ring
end LeastSquares
