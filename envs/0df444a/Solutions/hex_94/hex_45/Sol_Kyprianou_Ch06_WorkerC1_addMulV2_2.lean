-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.addMulV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:30.484134+00:00
-- url     : https://prove2.me/submissions/9d683aeb-7c2e-4a7f-ad45-1e2074e73e24

import Mathlib
set_option autoImplicit false
theorem solution
    (a b c : Real) : (a + b) * c = a * c + b * c := by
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
