-- Prove2me | solution 2 for cyclotomic5_factored
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:30.998471+00:00
-- url     : https://prove2.me/submissions/994c6b23-7847-40f4-a71c-2e2f7046171a

import Mathlib.Tactic.Ring
theorem solution (a b : ℤ) : (a + b) * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) = a ^ 5 + b ^ 5 := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
