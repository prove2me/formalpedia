-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.powTwoEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:04.712725+00:00
-- url     : https://prove2.me/submissions/b3347424-580e-42c6-b90a-0b3fb5e5911d

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : a ^ 2 = a * a := by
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
