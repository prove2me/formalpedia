-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC2.addNegCancelTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.436869+00:00
-- url     : https://prove2.me/submissions/df1df3ec-e5d4-4c4f-9acf-da9764f6b055

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a + -a = 0 := by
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
