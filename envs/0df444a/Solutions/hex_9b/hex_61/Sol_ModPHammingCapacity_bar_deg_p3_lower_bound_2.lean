-- Prove2me | solution 2 for ModPHammingCapacity.bar_deg_p3_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:56:44.179518+00:00
-- url     : https://prove2.me/submissions/ce0a7509-118d-424e-aedf-65e8598e1b5f

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_7d.hex_35.Thm_ModPHammingCapacity_three_dvd_barDeg_num
import Theorems.hex_c0.hex_cc.Thm_ModPHammingCapacity_zwPow_one_plus_mod6

open ModPHammingCapacity

theorem solution (n : Nat) :
    2 * ((2 ^ n : Nat) : Int) - 2 ≤ 3 * barDegP3 n := by
  have hdvd := three_dvd_barDeg_num n
  have hmul : 3 * barDegP3 n = 2 * ((2 ^ n : Nat) : Int) - zwTrace (zwPow (1, 1) n) :=
    Int.mul_ediv_cancel' hdvd
  rw [hmul]
  have htr : zwTrace (zwPow (1, 1) n) ≤ 2 := by
    rw [zwPow_one_plus_mod6]
    have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases h6 with h | h | h | h | h | h <;> rw [h] <;> decide
  omega
