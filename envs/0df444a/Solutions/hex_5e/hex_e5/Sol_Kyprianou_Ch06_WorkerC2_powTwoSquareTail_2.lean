-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC2.powTwoSquareTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:04.397481+00:00
-- url     : https://prove2.me/submissions/6f83ec91-6f04-4aa0-85c3-d5b6f41c4951

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a ^ 2 = a * a := by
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
