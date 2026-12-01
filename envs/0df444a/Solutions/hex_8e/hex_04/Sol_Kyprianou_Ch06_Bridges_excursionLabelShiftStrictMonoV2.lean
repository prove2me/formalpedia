-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.excursionLabelShiftStrictMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:33:47.198988+00:00
-- url     : https://prove2.me/submissions/5d00784a-a3d3-4de4-a547-96bb79d9796c

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution (s t : NNReal) (h : s < t) : (s : WithTop NNReal) < (t : WithTop NNReal) := by
  exact WithTop.coe_lt_coe.mpr h
