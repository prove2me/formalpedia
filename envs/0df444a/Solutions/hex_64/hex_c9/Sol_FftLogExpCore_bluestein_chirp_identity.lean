-- Prove2me | solution 1 for FftLogExpCore.bluestein_chirp_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:54:46.660111+00:00
-- url     : https://prove2.me/submissions/e2cd7773-47df-4882-aaa4-a7afa891118d

import Definitions.hex_8c.hex_ba.Def_FftLogExpCore_8DAB2R

open FftLogExpCore

theorem solution (j k : Int) :
    2 * (j * k) = j * j + k * k - (j - k) * (j - k) := by
  have h1 : (j - k) * (j - k) = j * j - 2 * (j * k) + k * k := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm k j]; omega
  rw [h1]; omega
