-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.mulZeroMarkTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:15.745488+00:00
-- url     : https://prove2.me/submissions/1de4d318-323b-4b64-9c91-b6b791093313

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a * 0 = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
