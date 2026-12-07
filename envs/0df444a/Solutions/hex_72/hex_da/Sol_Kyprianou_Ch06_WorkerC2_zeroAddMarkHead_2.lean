-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.zeroAddMarkHead
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:16.581488+00:00
-- url     : https://prove2.me/submissions/9f3706be-072c-4b9c-a47d-1e47bba35f7d

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : 0 + a = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
