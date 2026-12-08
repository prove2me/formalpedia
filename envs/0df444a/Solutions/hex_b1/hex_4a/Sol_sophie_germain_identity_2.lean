-- Prove2me | solution 2 for sophie_germain_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:44.107398+00:00
-- url     : https://prove2.me/submissions/f66b583d-6724-4e18-99e1-4771d82ddfff

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
theorem solution (a b : ℤ) : a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * b ^ 2 + 2 * a * b) * (a ^ 2 + 2 * b ^ 2 - 2 * a * b) := by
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
