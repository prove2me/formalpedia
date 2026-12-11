-- Prove2me | solution 1 for ReinhartNDL.two_mul_sumNat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:40:25.736752+00:00
-- url     : https://prove2.me/submissions/4e9cd76f-0298-43c0-a073-29d8ef365bbc

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem solution (n : Nat) : 2 * sumNat n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    cases k with
    | zero => rfl
    | succ j =>
      have hj : j + 1 - 1 = j := rfl
      have hj2 : j + 1 + 1 - 1 = j + 1 := rfl
      rw [hj] at ih
      rw [hj2]
      rw [Nat.mul_add 2, ih]
      have h1 : (j + 1) * j + 2 * (j + 1) = (j + 2) * (j + 1) := by
        rw [Nat.add_mul j 2 (j + 1), Nat.mul_comm (j + 1) j]
      exact h1
