-- Prove2me | solution 1 for CovariantQECGeometry.binom_double_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:52:43.700542+00:00
-- url     : https://prove2.me/submissions/942a4ad8-c3d7-4a0d-8e2a-bec6d91cf4ab

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution :
    ∀ k : Nat, 1 ≤ k → 2 * binom (2 * k) k ≤ binom (2 * (k + 1)) (k + 1) := by
  intro k hk
  cases k with
  | zero => omega
  | succ m =>
      have h1 : 2 * (m + 1 + 1) = (2 * (m + 1) + 1) + 1 := by omega
      rw [h1]
      simp [binom]
      have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      omega
