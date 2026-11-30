-- Prove2me | solution 1 for one_plus_two_div_le_three_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:33:38.082887+00:00
-- url     : https://prove2.me/submissions/3d1ed86d-c46d-426d-be61-a662fcc36535

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 + 2 / u ≤ 3 / u := by
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have h1 : 1 ≤ 1 / u := by
    rw [one_le_div hu0]
    exact hu1
  have h3 : 3 / u = 1 / u + 2 / u := by field_simp; ring
  rw [h3]
  linarith
