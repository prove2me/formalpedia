-- Prove2me | solution 1 for HarmonicFrameUncertainty.sumNat_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:44:09.350626+00:00
-- url     : https://prove2.me/submissions/b019ef65-a9f3-4751-b389-ff0e27f74277

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (xs ys : List Nat) :
    sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons a tl ih => simp [sumNat, ih, Nat.add_assoc]
