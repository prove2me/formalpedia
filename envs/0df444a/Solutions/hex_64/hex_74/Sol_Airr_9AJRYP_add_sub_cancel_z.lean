-- Prove2me | solution 1 for Airr_9AJRYP.add_sub_cancel_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:15:31.1736+00:00
-- url     : https://prove2.me/submissions/f4e78c1c-9373-4306-a4b6-a43bb4480288

import Theorems.hex_22.hex_41.Thm_Airr_9AJRYP_succ_sub_succ_z

open Airr_9AJRYP

theorem solution (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ k ih =>
    calc
      (a + (k + 1)) - (k + 1) = ((a + k) + 1) - (k + 1) := rfl
      _ = (a + k) - k := succ_sub_succ_z (a + k) k
      _ = a := ih
