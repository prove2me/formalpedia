-- Prove2me | solution 1 for OV98.sharp_lower_poly_gt_4n10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:56:24.003826+00:00
-- url     : https://prove2.me/submissions/78fa5c95-a2ef-4784-8444-09d2a089392e

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15
import Theorems.hex_5e.hex_ae.Thm_OV98_int_coeff_le_pow

open OV98

theorem solution (n : Nat) (hn : 34 ≤ n) :
    4 * (n : Int) ^ 10 <
    13 * (n : Int) ^ 10 - 246 * (n : Int) ^ 9 + 1025 * (n : Int) ^ 8 - 1396 * (n : Int) ^ 7 -
    60 * (n : Int) ^ 6 + 1680 * (n : Int) ^ 5 - 2208 * (n : Int) ^ 4 + 2276 * (n : Int) ^ 3 -
    1048 * (n : Int) ^ 2 + 276 * (n : Int) - 32 := by
  have h1 : (34 : Int) ≤ (n : Int) := by exact_mod_cast hn
  have hn0 : (0 : Int) ≤ (n : Int) := by omega
  have h10_9 : 246 * (n : Int) ^ 9 ≤ 9 * (n : Int) ^ 10 :=
    int_coeff_le_pow (n : Int) 246 9 9 hn0 (by omega)
  have h8_7 : 1400 * (n : Int) ^ 7 ≤ 1025 * (n : Int) ^ 8 :=
    int_coeff_le_pow (n : Int) 1400 1025 7 hn0 (by omega)
  have h7_6 : 60 * (n : Int) ^ 6 ≤ 4 * (n : Int) ^ 7 :=
    int_coeff_le_pow (n : Int) 60 4 6 hn0 (by omega)
  have h5_4 : 2208 * (n : Int) ^ 4 ≤ 1680 * (n : Int) ^ 5 :=
    int_coeff_le_pow (n : Int) 2208 1680 4 hn0 (by omega)
  have h3_2 : 1048 * (n : Int) ^ 2 ≤ 2276 * (n : Int) ^ 3 :=
    int_coeff_le_pow (n : Int) 1048 2276 2 hn0 (by omega)
  omega
