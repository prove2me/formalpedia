-- Prove2me | solution 2 for StrongBMVStabilitySharp.sumInt_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:44:07.620334+00:00
-- url     : https://prove2.me/submissions/cbd473b8-af89-426f-8fa1-ac2b28512904

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt, ih, Int.mul_add]
