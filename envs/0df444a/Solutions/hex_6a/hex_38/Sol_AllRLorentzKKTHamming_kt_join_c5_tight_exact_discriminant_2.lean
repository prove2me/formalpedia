-- Prove2me | solution 2 for AllRLorentzKKTHamming.kt_join_c5_tight_exact_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:51:00.409473+00:00
-- url     : https://prove2.me/submissions/78b273ae-9ef9-4ccc-ab5d-3fbd6ccd8654

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT
import Theorems.hex_7f.hex_d8.Thm_AllRLorentzKKTHamming_int_mul4
import Theorems.hex_3f.hex_31.Thm_AllRLorentzKKTHamming_int_pow2_eq
import Theorems.hex_ba.hex_fe.Thm_AllRLorentzKKTHamming_int_sq_nonneg
import Theorems.hex_6d.hex_61.Thm_AllRLorentzKKTHamming_int_sub_sq

open AllRLorentzKKTHamming

theorem solution (t : Int) :
    0 < 25 * t ^ 2 - 70 * t + 85 := by
  have hid : 25 * t ^ 2 - 70 * t + 85 = (5 * t - 7) * (5 * t - 7) + 36 := by
    rw [int_pow2_eq t, int_sub_sq]
    have a : (5 * t) * (5 * t) = 25 * (t * t) := by rw [int_mul4 5 t 5 t]; omega
    omega
  have hsq : 0 ≤ (5 * t - 7) * (5 * t - 7) := int_sq_nonneg (5 * t - 7)
  omega
