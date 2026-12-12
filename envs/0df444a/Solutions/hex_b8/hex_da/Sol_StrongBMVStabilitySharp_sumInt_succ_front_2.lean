-- Prove2me | solution 2 for StrongBMVStabilitySharp.sumInt_succ_front
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:44:57.80788+00:00
-- url     : https://prove2.me/submissions/a6a34c2b-0cef-4546-b910-58628359449f

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    change sumInt (k + 1) f + f (k + 1) = f 0 + (sumInt k (fun i => f (i + 1)) + f (k + 1))
    rw [ih]
    omega
