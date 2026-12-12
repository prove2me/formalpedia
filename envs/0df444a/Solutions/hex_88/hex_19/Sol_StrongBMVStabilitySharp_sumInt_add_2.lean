-- Prove2me | solution 2 for StrongBMVStabilitySharp.sumInt_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:44:24.126631+00:00
-- url     : https://prove2.me/submissions/b9f063de-27d0-4652-887d-04d92d60c079

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt, ih]; omega
