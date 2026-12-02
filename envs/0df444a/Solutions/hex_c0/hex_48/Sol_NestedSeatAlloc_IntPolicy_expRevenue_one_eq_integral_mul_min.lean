-- Prove2me | solution 1 for NestedSeatAlloc.IntPolicy.expRevenue_one_eq_integral_mul_min
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:00:55.877971+00:00
-- url     : https://prove2.me/submissions/42cb8af5-28bd-4c3e-99cb-fcfd1fcf2633

import Mathlib
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory NestedSeatAlloc.IntPolicy


theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (f p : ℕ → ℝ) (s : ℝ) :
    expRevenue P X f p 1 s = ∫ ω, f 1 * min s (X 1 ω) ∂P := by
  unfold expRevenue
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [revenue]
  split_ifs with h
  · rw [min_eq_left h.le]
  · rw [min_eq_right (le_of_not_gt h)]
