-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC2.powZeroDiscountBase
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.136833+00:00
-- url     : https://prove2.me/submissions/61a58810-5dad-4670-a34f-8833dc408584

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a ^ 0 = 1 := by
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
