-- Prove2me | solution 1 for Airr_9TJVTH.lt_add_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:18:59.998181+00:00
-- url     : https://prove2.me/submissions/f05a65f3-fbcf-476f-a019-93b63a67b067

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH
import Theorems.hex_8e.hex_25.Thm_Airr_9TJVTH_add_comm_z
import Theorems.hex_4c.hex_13.Thm_Airr_9TJVTH_le_add_right_z

open Airr_9TJVTH

theorem solution (a d : Nat) : a < a + (d + 1) := by
  have h : a + 1 ≤ (a + 1) + d := le_add_right_z (a + 1) d
  have heq : (a + 1) + d = a + (d + 1) := by
    calc
      (a + 1) + d = a + (1 + d) := Nat.add_assoc a 1 d
      _ = a + (d + 1) := congrArg (a + ·) (add_comm_z 1 d)
  exact heq ▸ h
