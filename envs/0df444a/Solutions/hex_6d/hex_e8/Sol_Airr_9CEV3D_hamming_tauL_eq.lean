-- Prove2me | solution 1 for Airr_9CEV3D.hamming_tauL_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:50:24.05655+00:00
-- url     : https://prove2.me/submissions/b7527bea-f4a8-4f37-a0e2-b7cdf6830472

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (n q : Nat) :
    hammingTauL n q = hammingTrans n q + powNat q (n - 1) := by
  unfold hammingTauL hammingTrans
  rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
