-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.subSelfDiscountDiff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.180571+00:00
-- url     : https://prove2.me/submissions/bfda966f-e0b2-427c-9982-715affb17cb2

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a - a = 0 := by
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
