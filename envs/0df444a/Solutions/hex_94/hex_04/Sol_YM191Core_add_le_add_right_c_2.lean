-- Prove2me | solution 2 for YM191Core.add_le_add_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:33:30.16799+00:00
-- url     : https://prove2.me/submissions/4502c425-35fe-44e8-abb0-e4ee29fccc8a

import Theorems.hex_6a.hex_80.Thm_YM191Core_add_comm_c
import Theorems.hex_af.hex_d8.Thm_YM191Core_add_le_add_left_c

open YM191Core

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : a + k ≤ b + k := by
  rw [add_comm_c a k, add_comm_c b k]
  exact add_le_add_left_c k h
