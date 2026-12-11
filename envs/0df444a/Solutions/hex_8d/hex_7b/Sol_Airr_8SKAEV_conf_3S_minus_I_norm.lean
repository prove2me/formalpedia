-- Prove2me | solution 1 for Airr_8SKAEV.conf_3S_minus_I_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:48:40.809044+00:00
-- url     : https://prove2.me/submissions/ff04ea31-5a3f-4f0a-9c8d-c5ffdd665e9a

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (s q : Int) (hs : s * s = q) :
    (3 * s - 1) * (-3 * s - 1) = 1 - 9 * q := by
  rw [← hs, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
  have h9 : (3 * s) * ((-3) * s) = -(9 * (s * s)) := by
    rw [Int.mul_assoc 3 s ((-3) * s), Int.mul_left_comm s (-3) s, ← Int.mul_assoc 3 (-3) (s * s)]
    have hc : (3 : Int) * (-3) = -9 := by decide
    rw [hc, Int.neg_mul]
  have hneg3 : -3 * s = (-3) * s := by omega
  change (3 * s) * (-3 * s) - 3 * s - (-3 * s - 1) = 1 - 9 * (s * s)
  rw [hneg3, h9]
  omega
