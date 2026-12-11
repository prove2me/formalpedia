-- Prove2me | solution 1 for Airr_9X9R25.hyp_d_quot_eps1_theta0_none
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:32:54.850363+00:00
-- url     : https://prove2.me/submissions/b161bafc-831f-446b-8dbb-f6f4640d1429

import Theorems.hex_e6.hex_26.Thm_Airr_9X9R25_four_d_plus_4_lt_4pow2
import Theorems.hex_6d.hex_98.Thm_Airr_9X9R25_quot_eps1_no_collapse_from_bound

open Airr_9X9R25

theorem solution (a d n : Nat) (ha : 1 ≤ a) (hd : 2 ≤ d) (hn : 4 ≤ n) :
    (a - 1) * (2 * (2 ^ d * n) - 2 - (d + 2)) ≠ a * (2 ^ d * n) := by
  have h1 : 2 * (d + 2) + 4 < 2 ^ d * 4 := by
    have h4 := four_d_plus_4_lt_4pow2 d hd
    omega
  have h2 : 2 ^ d * 4 ≤ 2 ^ d * n := Nat.mul_le_mul_left (2 ^ d) hn
  exact quot_eps1_no_collapse_from_bound a (d + 2) (2 ^ d * n) ha (Nat.lt_of_lt_of_le h1 h2)
