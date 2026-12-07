-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.addZeroMarkTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:16.583466+00:00
-- url     : https://prove2.me/submissions/4f0af174-407b-494f-b4e2-a515464ab746

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a + 0 = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
