-- Prove2me | solution 2 for cyclotomic_five_factor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:33.146279+00:00
-- url     : https://prove2.me/submissions/0f481ed0-5068-4488-a221-ecc9f6f60a6d

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
theorem solution (a b : ℤ) : a ^ 5 + b ^ 5 = (a + b) * (a ^ 4 - a ^ 3 * b + a ^ 2 * b ^ 2 - a * b ^ 3 + b ^ 4) := by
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
