-- Prove2me | solution 2 for cyclotomic_phi5_congruence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:15.122682+00:00
-- url     : https://prove2.me/submissions/3538b99e-286d-49a6-926b-ff3a7b985954

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
theorem solution (a b : ℤ) : a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4 - 5 * b ^ 4 = (a + b) * (a ^ 3 - 2 * a ^ 2 * b + 3 * a * b ^ 2 - 4 * b ^ 3) := by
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
