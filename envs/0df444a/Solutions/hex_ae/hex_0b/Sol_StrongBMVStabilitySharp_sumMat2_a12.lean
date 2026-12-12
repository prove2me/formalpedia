-- Prove2me | solution 1 for StrongBMVStabilitySharp.sumMat2_a12
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:42:55.786474+00:00
-- url     : https://prove2.me/submissions/5971ee86-b653-43f5-a6af-cfe18f2b88eb

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (f : Nat → Mat2) :
    (sumMat2 n f).a12 = sumInt n (fun i => (f i).a12) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumMat2, sumInt, Mat2.add, ih]
