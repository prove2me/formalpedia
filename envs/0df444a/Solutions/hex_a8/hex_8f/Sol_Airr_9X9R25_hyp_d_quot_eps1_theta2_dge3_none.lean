-- Prove2me | solution 1 for Airr_9X9R25.hyp_d_quot_eps1_theta2_dge3_none
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:33:28.244917+00:00
-- url     : https://prove2.me/submissions/a773b488-ac52-4264-82ae-57fb278cde0f

import Theorems.hex_6d.hex_98.Thm_Airr_9X9R25_quot_eps1_no_collapse_from_bound
import Theorems.hex_52.hex_3a.Thm_Airr_9X9R25_six_d_plus_8_lt_4pow2

open Airr_9X9R25

theorem solution (a d n : Nat) (ha : 1 ≤ a) (hd : 3 ≤ d) (hn : 4 ≤ n) :
    (a - 1) * (2 * (2 ^ d * n) - 2 - (3 * d + 2)) ≠ a * (2 ^ d * n) := by
  have h1 : 2 * (3 * d + 2) + 4 < 2 ^ d * 4 := by
    have h6 := six_d_plus_8_lt_4pow2 d hd
    omega
  have h2 : 2 ^ d * 4 ≤ 2 ^ d * n := Nat.mul_le_mul_left (2 ^ d) hn
  exact quot_eps1_no_collapse_from_bound a (3 * d + 2) (2 ^ d * n) ha (Nat.lt_of_lt_of_le h1 h2)
