-- Prove2me | solution 1 for QuantumKineticProofreading.T05_N1_hopfield_gap_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:36:47.169992+00:00
-- url     : https://prove2.me/submissions/eb647802-2e5e-481e-9371-dd51f171f023

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (p q Om g gphi : Int) :
    p * p * n1DrivenDen p q Om g gphi - q * q * n1DrivenNum p Om g gphi =
    p * p * q * (q - p) * (q * (g * g) - 4 * (Om * Om) * p) := by
  unfold n1DrivenNum n1DrivenDen
  -- Expand both sides explicitly via distributivity
  have hL1 : p * p * (q * (4 * (Om * Om) * (p * p) + p * q * g * gphi + q * q * (g * g))) =
      4 * (Om * Om) * (p * p * p * p) * q + (p * p * p) * (q * q) * (g * gphi) + (p * p) * (q * q * q) * (g * g) := by
    simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hL2 : q * q * (p * p * p * (4 * (Om * Om) + g * g + g * gphi)) =
      4 * (Om * Om) * (p * p * p) * (q * q) + (p * p * p) * (q * q) * (g * g) + (p * p * p) * (q * q) * (g * gphi) := by
    simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hR : p * p * q * (q - p) * (q * (g * g) - 4 * (Om * Om) * p) =
      (p * p) * (q * q * q) * (g * g) - 4 * (Om * Om) * (p * p * p) * (q * q)
      - (p * p * p) * (q * q) * (g * g) + 4 * (Om * Om) * (p * p * p * p) * q := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  omega
