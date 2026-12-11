-- Prove2me | solution 2 for YM190.sub_le_sub_left_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:53:50.271303+00:00
-- url     : https://prove2.me/submissions/e2df1fa4-ab92-4466-8bd6-d0fa7a3d0ae8

import Mathlib

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : k - b ≤ k - a := by omega
