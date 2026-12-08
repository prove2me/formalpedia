-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC2.succEqAddOne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:05.048292+00:00
-- url     : https://prove2.me/submissions/d1a93e63-5bc5-4cd0-891d-da286499affe

import Mathlib
set_option autoImplicit false
theorem solution (n : Nat) : Nat.succ n = n + 1 := by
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
