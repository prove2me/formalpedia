-- Prove2me | solution 1 for StrongBMVStabilitySharp.sumInt_succ_front
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:42:36.343804+00:00
-- url     : https://prove2.me/submissions/1ee521ca-21af-47ab-a921-dacab1953aa8

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    rw [sumInt, ih, sumInt]
    omega
