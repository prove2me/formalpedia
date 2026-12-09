-- Prove2me | solution 1 for DistanceThreeEigSwitching.quad_strict_ge_five
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:23:43.158891+00:00
-- url     : https://prove2.me/submissions/aaf5bd05-5b6d-4243-89ba-5b5a630dadc2

import Definitions.hex_76.hex_0b.Def_DistanceThreeEigSwitchingCore_87HTDY

open DistanceThreeEigSwitching

theorem solution (t : Nat) (ht : t ≥ 5) :
    6 * (t - 2) * (t - 2) > 2 * t * (t - 1) := by
  have helper : ∀ k : Nat, 6 * (k + 3) * (k + 3) > 2 * (k + 5) * (k + 4) := by
    intro k
    have hL : 6 * (k + 3) * (k + 3) = 6 * (k * k) + 36 * k + 54 := by
      rw [Nat.mul_add 6 k 3, Nat.add_mul (6 * k) (6 * 3) (k + 3), Nat.mul_add (6 * k) k 3, Nat.mul_add (6 * 3) k 3]
      have : 6 * k * k = 6 * (k * k) := Nat.mul_assoc 6 k k
      omega
    have hR : 2 * (k + 5) * (k + 4) = 2 * (k * k) + 18 * k + 40 := by
      rw [Nat.mul_add 2 k 5, Nat.add_mul (2 * k) (2 * 5) (k + 4), Nat.mul_add (2 * k) k 4, Nat.mul_add (2 * 5) k 4]
      have : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
      omega
    omega
  have ht' : t = (t - 5) + 5 := by omega
  have ht1 : t - 1 = (t - 5) + 4 := by omega
  have ht2 : t - 2 = (t - 5) + 3 := by omega
  have h := helper (t - 5)
  rw [← ht2, ← ht1, ← ht'] at h
  exact h
