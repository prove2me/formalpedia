-- Prove2me | solution 2 for StrongBMVStabilitySharp.sum_lin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:49:48.191439+00:00
-- url     : https://prove2.me/submissions/07124270-cbc7-4a6d-ad2d-42c5ba0c8430

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) : 2 * sumInt n (fun i => (i : Int)) = (n : Int) * ((n : Int) - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hc]
    have hexp : ((k : Int) + 1) * ((k : Int) + 1 - 1) = (k : Int) * ((k : Int) - 1) + 2 * (k : Int) := by
      have e : (k : Int) + 1 - 1 = (k : Int) := by omega
      rw [e, Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
    rw [hexp]; omega
