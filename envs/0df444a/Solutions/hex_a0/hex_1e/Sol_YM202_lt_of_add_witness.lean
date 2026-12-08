-- Prove2me | solution 1 for YM202.lt_of_add_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T13:28:30.684592+00:00
-- url     : https://prove2.me/submissions/1cde346f-1e08-47de-b4a6-ffa91c733a21

import Theorems.hex_8c.hex_57.Thm_YM202_le_add_right_z
import Theorems.hex_f0.hex_5b.Thm_YM202_succ_le_succ_z

open YM202

theorem solution (a b k : Nat) (h : b = a + Nat.succ k) : a < b := by
  rw [h]
  exact succ_le_succ_z (le_add_right_z a k)
