-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.subZeroMarkTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:15.771879+00:00
-- url     : https://prove2.me/submissions/7dcc2fd1-891d-4d86-a49b-1743f80b83fd

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a - 0 = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
