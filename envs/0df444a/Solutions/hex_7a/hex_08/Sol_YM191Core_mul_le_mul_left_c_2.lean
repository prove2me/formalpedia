-- Prove2me | solution 2 for YM191Core.mul_le_mul_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:34:04.035+00:00
-- url     : https://prove2.me/submissions/fafe459d-09ad-4a5f-a743-7831b5e46ec8

import Theorems.hex_93.hex_b4.Thm_YM191Core_le_add_right_c

open YM191Core

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le_trans ih (le_add_right_c _ k)
