-- Prove2me | solution 1 for AllRLorentzKKTHamming.turan_ud_equality_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:42:28.952105+00:00
-- url     : https://prove2.me/submissions/4bfac2ef-6ce1-4a75-b4d1-0a39342a31bb

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT
import Theorems.hex_7f.hex_d8.Thm_AllRLorentzKKTHamming_int_mul4
import Theorems.hex_3f.hex_31.Thm_AllRLorentzKKTHamming_int_pow2_eq

open AllRLorentzKKTHamming

theorem solution (d r q : Int) :
    d * ((r - 1) * q) ^ 2 + d * (r - 1) * q ^ 2 = d * r * (r - 1) * q ^ 2 := by
  rw [int_pow2_eq ((r - 1) * q), int_pow2_eq q]
  have h1 : ((r - 1) * q) * ((r - 1) * q) = ((r - 1) * (r - 1)) * (q * q) := int_mul4 (r - 1) q (r - 1) q
  have h2 : (r - 1) * (r - 1) + (r - 1) = r * (r - 1) := by
    rw [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  rw [h1]
  have h3 : d * (((r - 1) * (r - 1)) * (q * q)) + d * (r - 1) * (q * q) =
            d * (((r - 1) * (r - 1) + (r - 1)) * (q * q)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_assoc d (r - 1) (q * q)]
  rw [h3, h2, ← Int.mul_assoc d (r * (r - 1)) (q * q), ← Int.mul_assoc d r (r - 1)]
