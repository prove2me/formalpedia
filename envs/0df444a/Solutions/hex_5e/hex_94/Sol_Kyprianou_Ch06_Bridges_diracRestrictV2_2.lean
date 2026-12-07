-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.diracRestrictV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:57.712492+00:00
-- url     : https://prove2.me/submissions/0495bc52-5ce2-492f-b08e-65a149482b7e

import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (a : α) : (MeasureTheory.Measure.dirac a) Set.univ = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
