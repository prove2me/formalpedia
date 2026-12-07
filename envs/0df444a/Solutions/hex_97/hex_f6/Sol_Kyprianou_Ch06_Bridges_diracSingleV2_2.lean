-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.diracSingleV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:17.363647+00:00
-- url     : https://prove2.me/submissions/a4013dc0-ff38-42df-bff4-a3de6ef4e48a

import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (a : α) : (MeasureTheory.Measure.dirac a) {a} = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
