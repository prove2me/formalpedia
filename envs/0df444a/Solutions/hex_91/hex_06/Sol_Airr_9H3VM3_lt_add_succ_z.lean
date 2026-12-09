-- Prove2me | solution 1 for Airr_9H3VM3.lt_add_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:57:24.628341+00:00
-- url     : https://prove2.me/submissions/8a7d95dd-3a39-4b26-81da-07f37390fb30

import Theorems.hex_d8.hex_4b.Thm_Airr_9H3VM3_le_add_right_z

open Airr_9H3VM3

theorem solution (a b : Nat) : a < a + (b + 1) :=
  Nat.succ_le_succ (le_add_right_z a b)
