-- Prove2me | solution 1 for YM191Core.mul_le_mul_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:34:20.969342+00:00
-- url     : https://prove2.me/submissions/b38a3e29-8d23-47eb-bfb8-8f04ae9aa7d9

import Theorems.hex_2c.hex_65.Thm_YM191Core_mul_comm_c
import Theorems.hex_7a.hex_08.Thm_YM191Core_mul_le_mul_left_c

open YM191Core

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : a * k ≤ b * k := by
  rw [mul_comm_c a k, mul_comm_c b k]
  exact mul_le_mul_left_c k h
