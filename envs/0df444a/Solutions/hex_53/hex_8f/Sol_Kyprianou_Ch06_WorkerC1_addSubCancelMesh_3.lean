-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.addSubCancelMesh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:04.229692+00:00
-- url     : https://prove2.me/submissions/d820cd5a-19b6-4aab-8613-f9cf35b459b8

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) : a + b - b = a := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
