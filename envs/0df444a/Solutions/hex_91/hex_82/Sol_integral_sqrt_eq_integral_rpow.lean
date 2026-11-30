-- Prove2me | solution 1 for integral_sqrt_eq_integral_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:33:43.88015+00:00
-- url     : https://prove2.me/submissions/7c5cb1a9-2962-416d-b064-b81c1b9e0e31

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Theorems.hex_32.hex_aa.Thm_sqrt_eq_rpow_half

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution :
    ∫ t in Set.Ioi (0 : ℝ), Real.sqrt t * Real.exp (-t) =
    ∫ t in Set.Ioi (0 : ℝ), t ^ ((2 : ℝ)⁻¹) * Real.exp (-t) := by
  congr 1
  ext t
  rw [sqrt_eq_rpow_half]
