-- Prove2me | solution 1 for StrongBMVStabilitySharp.sumInt_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:42:39.842123+00:00
-- url     : https://prove2.me/submissions/b6dc0aa8-0756-41c3-8b57-1d6abf657733

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumInt, sumInt, sumInt, ih]
    omega
