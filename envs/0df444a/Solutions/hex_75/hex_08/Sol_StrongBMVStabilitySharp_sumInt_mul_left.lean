-- Prove2me | solution 1 for StrongBMVStabilitySharp.sumInt_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:42:41.669265+00:00
-- url     : https://prove2.me/submissions/0413275c-02fc-420b-97ce-7c7e0c176484

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    rw [sumInt, sumInt, ih, Int.mul_add]
