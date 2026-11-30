-- Prove2me | solution 1 for LeastSquares.linear_innerProductProcess_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:17:48.538909+00:00
-- url     : https://prove2.me/submissions/ecccd6d3-ef56-4b27-8f70-325aaf06f4de

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
import Theorems.hex_37.hex_2d.Thm_LeastSquares_innerProductProcess_continuous_v


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set GaussianMeasure
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (w : Fin n → ℝ) :
    Continuous (fun (v : ↥(linearLocalizedBallImage n d δ x)) => innerProductProcess n v.1 w) := by
  -- innerProductProcess is continuous on all of EmpiricalSpace n
  have hcont := innerProductProcess_continuous_v n w
  -- Restriction to a subtype is continuous if the original function is continuous
  exact hcont.comp continuous_subtype_val
end LeastSquares
