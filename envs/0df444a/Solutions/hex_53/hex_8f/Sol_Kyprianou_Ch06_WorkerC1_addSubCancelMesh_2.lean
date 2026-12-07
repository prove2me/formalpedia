-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.addSubCancelMesh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:25.775395+00:00
-- url     : https://prove2.me/submissions/260253dd-dd0d-4ea4-b96c-3ef31bf65223

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) : a + b - b = a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
