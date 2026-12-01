-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.excursionLabelShiftMonoV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:35:31.575566+00:00
-- url     : https://prove2.me/submissions/29ac3dab-7f3e-4d04-842a-7f8a6e710192

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution (s t : NNReal) (h : s ≤ t) : (s : WithTop NNReal) ≤ (t : WithTop NNReal) := by
  exact WithTop.coe_le_coe.mpr h
