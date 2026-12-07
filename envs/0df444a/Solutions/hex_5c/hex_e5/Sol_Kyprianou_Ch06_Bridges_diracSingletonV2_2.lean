-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.diracSingletonV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:22:51.760119+00:00
-- url     : https://prove2.me/submissions/671ed509-3eba-447f-9142-628d788b41cc

import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory
set_option autoImplicit false
theorem solution
    (α : Type) [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    Measure.dirac a {a} = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
