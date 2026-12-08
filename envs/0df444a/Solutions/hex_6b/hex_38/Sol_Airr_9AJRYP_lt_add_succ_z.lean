-- Prove2me | solution 1 for Airr_9AJRYP.lt_add_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T11:19:29.027644+00:00
-- url     : https://prove2.me/submissions/f625c1a6-d2eb-4701-ad9c-88cbb27b5b22

import Theorems.hex_7a.hex_3f.Thm_Airr_9AJRYP_le_add_right_z

open Airr_9AJRYP

theorem solution (a b : Nat) : a < a + (b + 1) := by
  exact Nat.succ_le_succ (le_add_right_z a b)
