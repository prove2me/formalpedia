-- Prove2me | solution 1 for YM191Core.add_le_add_right_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:30:14.187699+00:00
-- url     : https://prove2.me/submissions/6e033848-94d7-4c26-ad4f-9daf416c2754

import Mathlib

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : a + k ≤ b + k := by
  omega
