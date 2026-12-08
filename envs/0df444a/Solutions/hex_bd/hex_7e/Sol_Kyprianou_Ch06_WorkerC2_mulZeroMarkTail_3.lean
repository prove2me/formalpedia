-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC2.mulZeroMarkTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.025918+00:00
-- url     : https://prove2.me/submissions/3c354c01-b5d1-4916-b90a-9b3ada1ad107

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a * 0 = 0 := by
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
