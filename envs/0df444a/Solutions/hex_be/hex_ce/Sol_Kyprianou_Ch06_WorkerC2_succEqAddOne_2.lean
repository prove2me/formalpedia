-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.succEqAddOne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:29.921481+00:00
-- url     : https://prove2.me/submissions/69f52156-b39f-49c5-a9f5-906808e53a2e

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : Nat.succ n = n + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
