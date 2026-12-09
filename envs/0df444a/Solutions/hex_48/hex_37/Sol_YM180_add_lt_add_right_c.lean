-- Prove2me | solution 1 for YM180.add_lt_add_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:39:33.972274+00:00
-- url     : https://prove2.me/submissions/55cbe115-bae4-453d-8e54-1ee9e6cc14b6

import Theorems.hex_30.hex_05.Thm_YM180_add_lt_add_left_c

open YM180

theorem solution {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact add_lt_add_left_c h c
