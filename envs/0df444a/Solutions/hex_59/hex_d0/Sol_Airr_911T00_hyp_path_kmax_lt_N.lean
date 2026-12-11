-- Prove2me | solution 1 for Airr_911T00.hyp_path_kmax_lt_N
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:46:47.843265+00:00
-- url     : https://prove2.me/submissions/27433744-6711-4fb6-8bb9-53ebd70fc2fd

import Theorems.hex_7e.hex_03.Thm_Airr_911T00_three_d_plus_2_lt_3pow2

open Airr_911T00

theorem solution (d n : Nat) (hd : 2 ≤ d) (hn : 3 ≤ n) :
    3 * d + 2 < 2 ^ d * n := by
  have h1 : 3 * d + 2 < 2 ^ d * 3 := three_d_plus_2_lt_3pow2 d hd
  have h2 : 2 ^ d * 3 ≤ 2 ^ d * n := Nat.mul_le_mul_left (2 ^ d) hn
  omega
