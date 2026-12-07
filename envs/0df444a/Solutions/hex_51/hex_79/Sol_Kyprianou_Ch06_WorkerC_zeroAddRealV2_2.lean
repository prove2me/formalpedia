-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.zeroAddRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:13.677118+00:00
-- url     : https://prove2.me/submissions/e28a68e4-8a56-4de3-bf62-6768de8a4e69

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : 0 + a = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
