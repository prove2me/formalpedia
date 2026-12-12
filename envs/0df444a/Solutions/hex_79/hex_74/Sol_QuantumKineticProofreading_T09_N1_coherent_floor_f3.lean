-- Prove2me | solution 1 for QuantumKineticProofreading.T09_N1_coherent_floor_f3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:37:53.233633+00:00
-- url     : https://prove2.me/submissions/278ec839-4e8a-40cb-b2b3-1ed07c404eb6

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos

open QuantumKineticProofreading

theorem solution (p q Om g : Int)
    (hp : 0 < p) (hq : p < q) (hOm : 0 < Om) :
    p * p * p * (q * (4 * (Om * Om) * (p * p) + (q * q) * (g * g))) <
    q * q * q * n1DrivenNum p Om g 0 := by
  unfold n1DrivenNum
  have hdiff : q * q * q * (p * p * p * (4 * (Om * Om) + g * g + g * 0)) -
               p * p * p * (q * (4 * (Om * Om) * (p * p) + q * q * (g * g))) =
               4 * (Om * Om) * (p * p * p) * q * (q - p) * (q + p) := by
    have hqp2 : (q - p) * (q + p) = q * q - p * p := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]
      omega
    have hR : 4 * (Om * Om) * (p * p * p) * q * (q - p) * (q + p) =
              4 * (Om * Om) * (p * p * p) * q * (q * q - p * p) := by
      rw [Int.mul_assoc (4 * (Om * Om) * (p * p * p) * q) (q - p) (q + p), hqp2]
    rw [hR, Int.mul_zero, Int.add_zero]
    have hA : q * q * q * (p * p * p * (4 * (Om * Om) + g * g)) =
              4 * (Om * Om) * (p * p * p) * q * (q * q) + (p * p * p) * (q * q * q) * (g * g) := by
      rw [Int.mul_add, Int.mul_add]
      have a1 : q * q * q * (p * p * p * (4 * (Om * Om))) = 4 * (Om * Om) * (p * p * p) * q * (q * q) := by ac_rfl
      have a2 : q * q * q * (p * p * p * (g * g)) = (p * p * p) * (q * q * q) * (g * g) := by ac_rfl
      rw [a1, a2]
    have hB : p * p * p * (q * (4 * (Om * Om) * (p * p) + q * q * (g * g))) =
              4 * (Om * Om) * (p * p * p) * q * (p * p) + (p * p * p) * (q * q * q) * (g * g) := by
      rw [Int.mul_add, Int.mul_add]
      have b1 : p * p * p * (q * (4 * (Om * Om) * (p * p))) = 4 * (Om * Om) * (p * p * p) * q * (p * p) := by ac_rfl
      have b2 : p * p * p * (q * (q * q * (g * g))) = (p * p * p) * (q * q * q) * (g * g) := by ac_rfl
      rw [b1, b2]
    rw [hA, hB, Int.mul_sub]
    omega
  have hqpos : 0 < q := by omega
  have hqp : 0 < q - p := by omega
  have hqpp : 0 < q + p := by omega
  have h1 : 0 < 4 * (Om * Om) := int_mul_pos (by omega) (int_mul_pos hOm hOm)
  have h2 : 0 < p * p * p := int_mul_pos (int_mul_pos hp hp) hp
  have h3 : 0 < 4 * (Om * Om) * (p * p * p) := int_mul_pos h1 h2
  have h4 : 0 < 4 * (Om * Om) * (p * p * p) * q := int_mul_pos h3 hqpos
  have h5 : 0 < 4 * (Om * Om) * (p * p * p) * q * (q - p) := int_mul_pos h4 hqp
  have h6 : 0 < 4 * (Om * Om) * (p * p * p) * q * (q - p) * (q + p) := int_mul_pos h5 hqpp
  omega
