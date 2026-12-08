-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC2.subZeroMarkTail
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:14.17602+00:00
-- url     : https://prove2.me/submissions/5a28cfad-16a5-4b7d-8a4c-6955ba534bdf

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a - 0 = a := by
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
