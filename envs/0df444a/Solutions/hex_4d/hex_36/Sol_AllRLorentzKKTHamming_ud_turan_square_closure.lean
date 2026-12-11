-- Prove2me | solution 1 for AllRLorentzKKTHamming.ud_turan_square_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:43:35.310623+00:00
-- url     : https://prove2.me/submissions/95a7fd6e-1a9d-4fee-8215-d0716dcdb0ba

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT
import Theorems.hex_7f.hex_d8.Thm_AllRLorentzKKTHamming_int_mul4

open AllRLorentzKKTHamming

theorem solution (s d sum_sq B : Int) (hs : 0 ≤ s) (hd : 0 < d)
    (h1 : s ≤ d * sum_sq) (h2 : d * (sum_sq * sum_sq) ≤ B * s) :
    s * s ≤ (d * B) * s := by
  have h1sq : s * s ≤ (d * sum_sq) * (d * sum_sq) := Int.mul_le_mul h1 h1 hs (by
    have := Int.le_trans hs h1; exact this)
  have heq : (d * sum_sq) * (d * sum_sq) = d * (d * (sum_sq * sum_sq)) := by
    rw [int_mul4 d sum_sq d sum_sq, Int.mul_assoc]
  have h2d : d * (d * (sum_sq * sum_sq)) ≤ d * (B * s) :=
    Int.mul_le_mul_of_nonneg_left h2 (by omega)
  have heq2 : d * (B * s) = (d * B) * s := (Int.mul_assoc d B s).symm
  omega
