-- Prove2me | solution 1 for YM190.mul_le_mul_right_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:48:32.312865+00:00
-- url     : https://prove2.me/submissions/50e3098a-66cf-4eab-b555-1c544f007b95

import Mathlib

theorem solution (c : Nat) {a b : Nat} (h : a ≤ b) : a * c ≤ b * c := Nat.mul_le_mul_right c h
