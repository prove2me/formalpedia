-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.succEqAddOneMesh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:23.005716+00:00
-- url     : https://prove2.me/submissions/11ea6ff8-0a16-4153-8239-19b6e166dea1

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : n.succ = n + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
