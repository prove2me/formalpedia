-- Prove2me | solution 1 for StrongBMVStabilitySharp.sumMat2_a21
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:43:07.091881+00:00
-- url     : https://prove2.me/submissions/c119df1c-4427-42fa-814e-fb380ff2515e

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (f : Nat → Mat2) :
    (sumMat2 n f).a21 = sumInt n (fun i => (f i).a21) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumMat2, sumInt, Mat2.add, ih]
