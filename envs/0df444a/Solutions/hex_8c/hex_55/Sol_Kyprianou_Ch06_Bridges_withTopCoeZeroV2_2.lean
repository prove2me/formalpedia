-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.withTopCoeZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:46.502545+00:00
-- url     : https://prove2.me/submissions/ce2690e3-cf01-4d05-86ed-59b2e760cdce

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution : ((0 : NNReal) : WithTop NNReal) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
