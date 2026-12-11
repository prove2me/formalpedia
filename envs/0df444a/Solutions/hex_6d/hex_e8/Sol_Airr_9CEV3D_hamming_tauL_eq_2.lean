-- Prove2me | solution 2 for Airr_9CEV3D.hamming_tauL_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:55:09.937262+00:00
-- url     : https://prove2.me/submissions/36106bca-9ef4-463e-a32a-e95a4fc65fb7

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (n q : Nat) :
    hammingTauL n q = hammingTrans n q + powNat q (n - 1) := by
  unfold hammingTauL hammingTrans
  rw [Nat.add_mul, Nat.one_mul]
