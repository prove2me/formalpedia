-- Prove2me | solution 2 for YM190.mul_le_mul_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:52:11.10883+00:00
-- url     : https://prove2.me/submissions/f9b4a669-ca8b-4dd6-895d-7c4b7449f4ba

import Theorems.hex_71.hex_b7.Thm_YM190_mul_comm_c
import Theorems.hex_9f.hex_63.Thm_YM190_mul_le_mul_left_c

open YM190

theorem solution (c : Nat) {a b : Nat} (h : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm_c a c, mul_comm_c b c]
  exact mul_le_mul_left_c c h
