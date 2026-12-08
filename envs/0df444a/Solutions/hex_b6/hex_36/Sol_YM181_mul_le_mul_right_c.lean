-- Prove2me | solution 1 for YM181.mul_le_mul_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:16:05.499688+00:00
-- url     : https://prove2.me/submissions/7a167dca-0978-48b3-b856-7c41ceeb055c

import Theorems.hex_6b.hex_b9.Thm_YM181_mul_le_mul_left_c

open YM181

theorem solution (c : Nat) {a b : Nat} (h : a ≤ b) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact mul_le_mul_left_c c h
