-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.measureRestrictUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:26:04.019426+00:00
-- url     : https://prove2.me/submissions/3614c1da-d426-4ddd-bf82-60c04aef6ee4

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) : MeasureTheory.Measure.restrict μ Set.univ = μ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
