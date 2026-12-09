-- Prove2me | solution 1 for Airr_9MBSZ3.lt_add_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:00:39.92718+00:00
-- url     : https://prove2.me/submissions/3ad85518-86cb-4b4a-b995-64ac1ccd3236

import Theorems.hex_b4.hex_2a.Thm_Airr_9MBSZ3_add_comm_z
import Theorems.hex_1f.hex_15.Thm_Airr_9MBSZ3_le_add_right_z

open Airr_9MBSZ3

theorem solution (a d : Nat) : a < a + (d + 1) := by
  have h : a + 1 ≤ (a + 1) + d := le_add_right_z (a + 1) d
  have heq : (a + 1) + d = a + (d + 1) := by
    calc
      (a + 1) + d = a + (1 + d) := Nat.add_assoc a 1 d
      _ = a + (d + 1) := congrArg (a + ·) (add_comm_z 1 d)
  exact heq ▸ h
