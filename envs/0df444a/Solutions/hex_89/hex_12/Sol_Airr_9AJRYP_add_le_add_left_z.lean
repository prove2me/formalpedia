-- Prove2me | solution 1 for Airr_9AJRYP.add_le_add_left_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:25:29.249727+00:00
-- url     : https://prove2.me/submissions/8abddbec-c853-4000-a083-707a1c1d2c35

import Theorems.hex_a3.hex_0f.Thm_Airr_9AJRYP_add_comm_z
import Theorems.hex_4e.hex_c8.Thm_Airr_9AJRYP_add_le_add_right_z

open Airr_9AJRYP

theorem solution {a b : Nat} (c : Nat) (h : a ≤ b) : c + a ≤ c + b := by
  rw [add_comm_z c a, add_comm_z c b]
  exact add_le_add_right_z h c
