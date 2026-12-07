-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.measureEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:01.397002+00:00
-- url     : https://prove2.me/submissions/3fea32a6-e367-478b-851b-7cd2f2570b59

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) : μ ∅ = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
