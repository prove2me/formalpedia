-- Prove2me | solution 1 for Airr_911T00.hyp_path_dim_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:46:31.059502+00:00
-- url     : https://prove2.me/submissions/43a5dfea-12b7-4876-b856-f340875ddec1

import Theorems.hex_e5.hex_db.Thm_Airr_911T00_mul_le_mul_both
import Theorems.hex_df.hex_ca.Thm_Airr_911T00_pow2_ge_4

open Airr_911T00

theorem solution (a d n : Nat) (ha : 1 ≤ a) (hd : 2 ≤ d) (hn : 3 ≤ n) :
    13 ≤ a + 2 ^ d * n := by
  have hp : 4 ≤ 2 ^ d := pow2_ge_4 d hd
  have hmul : 12 ≤ 2 ^ d * n := mul_le_mul_both hp hn
  omega
