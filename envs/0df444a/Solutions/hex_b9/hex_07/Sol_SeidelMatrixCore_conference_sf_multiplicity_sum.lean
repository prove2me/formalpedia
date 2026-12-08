-- Prove2me | solution 1 for SeidelMatrixCore.conference_sf_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:01:23.065887+00:00
-- url     : https://prove2.me/submissions/b33697e2-969b-4982-affd-93492ff40e9e

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (k : Nat) (hk : 1 ≤ k) :
    (4 * k + 1 + 1) / 2 + (4 * k + 1 - 3) / 2 + 1 = 4 * k + 1 := by
  omega
