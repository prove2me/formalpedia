-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftAddSubCancelLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:29.569634+00:00
-- url     : https://prove2.me/submissions/5d7b06b7-ab94-4795-9071-3e4a15d52887

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s t : NNReal) : s + t - s = t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
