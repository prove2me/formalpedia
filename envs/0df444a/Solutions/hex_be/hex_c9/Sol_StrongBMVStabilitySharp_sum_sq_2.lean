-- Prove2me | solution 2 for StrongBMVStabilitySharp.sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:50:04.760122+00:00
-- url     : https://prove2.me/submissions/1d75ca50-32e5-485b-9d27-75970902ce74

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (n : Nat) :
    6 * sumInt n (fun i => (i : Int) * (i : Int)) = (n : Int) * ((n : Int) - 1) * (2 * (n : Int) - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hc]
    have hexp : ((k : Int) + 1) * ((k : Int) + 1 - 1) * (2 * ((k : Int) + 1) - 1)
              = (k : Int) * ((k : Int) - 1) * (2 * (k : Int) - 1) + 6 * ((k : Int) * (k : Int)) := by
      have e1 : (k : Int) + 1 - 1 = (k : Int) := by omega
      have e2 : 2 * ((k : Int) + 1) - 1 = 2 * (k : Int) + 1 := by omega
      rw [e1, e2]
      have p1 : ((k : Int) + 1) * (k : Int) = (k : Int) * (k : Int) + (k : Int) := by
        rw [Int.add_mul, Int.one_mul]
      have p2 : (k : Int) * ((k : Int) - 1) = (k : Int) * (k : Int) - (k : Int) := by
        rw [Int.mul_sub, Int.mul_one]
      rw [p1, p2, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
      have a1 : (k : Int) * (k : Int) * (2 * (k : Int)) = 2 * ((k : Int) * (k : Int) * (k : Int)) :=
        Int.mul_left_comm ((k : Int) * (k : Int)) 2 (k : Int)
      have a2 : (k : Int) * (2 * (k : Int)) = 2 * ((k : Int) * (k : Int)) := Int.mul_left_comm (k : Int) 2 (k : Int)
      rw [a1, a2]; omega
    rw [hexp]; omega
