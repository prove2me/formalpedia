-- Prove2me | solution 1 for YM191Core.mul_le_mul_left_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:30:30.408773+00:00
-- url     : https://prove2.me/submissions/f7bc9614-a38c-4c6e-8ff0-7b6bd1074e1f

import Mathlib

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  exact Nat.mul_le_mul_left k h
