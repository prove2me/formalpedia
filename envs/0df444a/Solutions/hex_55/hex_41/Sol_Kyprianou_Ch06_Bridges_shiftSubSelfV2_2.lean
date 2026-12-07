-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftSubSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:52:57.733738+00:00
-- url     : https://prove2.me/submissions/ee52a63f-f53c-43a9-b41a-f38962508828

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : a - a = 0 := by 
  first | rfl | exact Iff.rfl | (ext; simp) | simp | simp_all | tauto | ring | omega | positivity
