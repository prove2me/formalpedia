-- Prove2me | solution 1 for Airr_8SKAEV.conf_DL_factorization_scalar
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:49:14.026291+00:00
-- url     : https://prove2.me/submissions/0dffd33b-3446-4d1c-88c5-81c2885872f2

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (s q : Int) (hs : s * s = q) :
    s * (3 * s - 1) = 3 * q - s := by
  rw [← hs, Int.mul_sub, Int.mul_one]
  have h3 : s * (3 * s) = 3 * (s * s) := by
    rw [Int.mul_left_comm]
  rw [h3]
