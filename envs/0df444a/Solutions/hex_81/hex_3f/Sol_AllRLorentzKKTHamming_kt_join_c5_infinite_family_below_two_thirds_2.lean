-- Prove2me | solution 2 for AllRLorentzKKTHamming.kt_join_c5_infinite_family_below_two_thirds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:50:43.381697+00:00
-- url     : https://prove2.me/submissions/2e8ea173-e6fe-48d5-b84b-629e38819c52

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT
import Theorems.hex_7f.hex_d8.Thm_AllRLorentzKKTHamming_int_mul4
import Theorems.hex_3f.hex_31.Thm_AllRLorentzKKTHamming_int_pow2_eq
import Theorems.hex_ba.hex_fe.Thm_AllRLorentzKKTHamming_int_sq_nonneg
import Theorems.hex_6d.hex_61.Thm_AllRLorentzKKTHamming_int_sub_sq

open AllRLorentzKKTHamming

theorem solution (t : Int) :
    0 < 25 * t ^ 2 - 55 * t + 120 := by
  have hid : 4 * (25 * t ^ 2 - 55 * t + 120) = (10 * t - 11) * (10 * t - 11) + 359 := by
    rw [int_pow2_eq t, int_sub_sq]
    have a : (10 * t) * (10 * t) = 100 * (t * t) := by rw [int_mul4 10 t 10 t]; omega
    omega
  have hsq : 0 ≤ (10 * t - 11) * (10 * t - 11) := int_sq_nonneg (10 * t - 11)
  omega
