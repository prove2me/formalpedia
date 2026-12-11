-- Prove2me | solution 1 for HypercubeStarConesSNF.strong_d4_sandwich_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:23:56.177495+00:00
-- url     : https://prove2.me/submissions/d67339ef-c2eb-4529-b9f7-34e2f6b9928d

import Theorems.hex_49.hex_ab.Thm_HypercubeStarConesSNF_pow2_ge_4d

open HypercubeStarConesSNF

theorem solution (k r : Nat) :
    2 * ((4 + k + 1) * (4 + k + 1) * (2 + r) - (4 + k + 2) * (4 + k + 2)) <
      2 ^ (4 + k) * ((4 + k) * (2 + r - 1) - 2) := by
  have hp : 4 * (4 + k) ≤ 2 ^ (4 + k) := pow2_ge_4d (4 + k) (by omega)
  have hm1 : 2 + r - 1 = r + 1 := by omega
  have hk4 : 4 + k = k + 4 := by omega
  have hk5 : 4 + k + 1 = k + 5 := by omega
  have hk6 : 4 + k + 2 = k + 6 := by omega
  rw [hm1]
  have hL1 : (4 + k + 1) * (4 + k + 1) = k * k + 10 * k + 25 := by
    rw [hk5, Nat.add_mul k 5 (k + 5), Nat.mul_add k k 5, Nat.mul_add 5 k 5]; omega
  have hL2 : (4 + k + 2) * (4 + k + 2) = k * k + 12 * k + 36 := by
    rw [hk6, Nat.add_mul k 6 (k + 6), Nat.mul_add k k 6, Nat.mul_add 6 k 6]; omega
  have hsub : (4 + k) * (r + 1) - 2 = (k + 4) * r + (k + 2) := by
    rw [hk4, Nat.mul_add (k + 4) r 1]; omega
  have hR : 4 * (4 + k) * ((k + 4) * r + (k + 2)) =
      (4 * (k * k) + 32 * k + 64) * r + (4 * (k * k) + 24 * k + 32) := by
    rw [hk4, Nat.mul_add (4 * (k + 4)) ((k + 4) * r) (k + 2)]
    have hr1 : 4 * (k + 4) * ((k + 4) * r) = (4 * ((k + 4) * (k + 4))) * r := by
      rw [← Nat.mul_assoc]; congr 1; rw [Nat.mul_assoc]
    have hsq : (k + 4) * (k + 4) = k * k + 8 * k + 16 := by
      rw [Nat.add_mul k 4 (k + 4), Nat.mul_add k k 4, Nat.mul_add 4 k 4]; omega
    have h4sq : 4 * (k * k + 8 * k + 16) = 4 * (k * k) + 32 * k + 64 := by
      rw [Nat.mul_add 4 (k * k + 8 * k) 16, Nat.mul_add 4 (k * k) (8 * k), ← Nat.mul_assoc 4 8 k]
    have hk2 : 4 * (k + 4) * (k + 2) = 4 * (k * k) + 24 * k + 32 := by
      rw [Nat.mul_add 4 k 4, Nat.add_mul (4 * k) 16 (k + 2), Nat.mul_add (4 * k) k 2, Nat.mul_add 16 k 2]
      have : 4 * k * k = 4 * (k * k) := Nat.mul_assoc 4 k k
      omega
    rw [hr1, hsq, h4sq, hk2]
  have hmul : 4 * (4 + k) * ((4 + k) * (r + 1) - 2) ≤ 2 ^ (4 + k) * ((4 + k) * (r + 1) - 2) :=
    Nat.mul_le_mul_right _ hp
  rw [hsub] at hmul ⊢
  rw [hR] at hmul
  have hLm : (k * k + 10 * k + 25) * (2 + r) = (k * k + 10 * k + 25) * r + 2 * (k * k + 10 * k + 25) := by
    rw [Nat.mul_add _ 2 r]; omega
  rw [hL1, hL2, hLm]
  have hle : 2 * ((k * k + 10 * k + 25) * r) ≤ (4 * (k * k) + 32 * k + 64) * r := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right r (by omega)
  omega
