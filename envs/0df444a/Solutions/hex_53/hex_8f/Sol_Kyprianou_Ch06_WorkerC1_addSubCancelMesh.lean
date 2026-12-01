-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.addSubCancelMesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:14:13.681739+00:00
-- url     : https://prove2.me/submissions/3347a366-fe95-4488-a9a9-80ce3360a23c

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) : a + b - b = a :=
  add_sub_cancel_right a b
