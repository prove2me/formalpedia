-- Prove2me | solution 1 for QuantumKExtendibility.supermultiplicativity_gap_exact_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:30:19.817202+00:00
-- url     : https://prove2.me/submissions/d44d7d80-91ba-495d-acb2-569aca6694ff

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (k P0 D1 Q0 D2 : Int) :
    k * ((k - 1) * (P0 * Q0) + D1 * D2) - ((k - 1) * P0 + D1) * ((k - 1) * Q0 + D2) =
      (k - 1) * (D1 - P0) * (D2 - Q0) := by
  have hL1 : k * ((k - 1) * (P0 * Q0) + D1 * D2) =
      k * ((k - 1) * (P0 * Q0)) + k * (D1 * D2) := Int.mul_add _ _ _
  have hL2 : ((k - 1) * P0 + D1) * ((k - 1) * Q0 + D2) =
      (k - 1) * P0 * ((k - 1) * Q0) + (k - 1) * P0 * D2 + D1 * ((k - 1) * Q0) + D1 * D2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hR : (k - 1) * (D1 - P0) * (D2 - Q0) =
      (k - 1) * (D1 * D2) - (k - 1) * (D1 * Q0) - (k - 1) * (P0 * D2) + (k - 1) * (P0 * Q0) := by
    have hprod : (D1 - P0) * (D2 - Q0) = D1 * D2 - D1 * Q0 - P0 * D2 + P0 * Q0 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [Int.mul_assoc, hprod, Int.mul_add, Int.mul_sub, Int.mul_sub]
  have hPQ : k * ((k - 1) * (P0 * Q0)) - (k - 1) * P0 * ((k - 1) * Q0) = (k - 1) * (P0 * Q0) := by
    have ha : (k - 1) * P0 * ((k - 1) * Q0) = (k - 1) * ((k - 1) * (P0 * Q0)) := by
      rw [Int.mul_assoc (k - 1) P0, Int.mul_comm P0 ((k - 1) * Q0), Int.mul_assoc (k - 1) Q0, Int.mul_comm Q0 P0]
    rw [ha, ← Int.sub_mul]
    have hsub : k - (k - 1) = 1 := by omega
    rw [hsub, Int.one_mul]
  have hD : k * (D1 * D2) - D1 * D2 = (k - 1) * (D1 * D2) := by
    rw [Int.sub_mul, Int.one_mul]
  have h1 : (k - 1) * P0 * D2 = (k - 1) * (P0 * D2) := Int.mul_assoc _ _ _
  have h2 : D1 * ((k - 1) * Q0) = (k - 1) * (D1 * Q0) := by
    rw [← Int.mul_assoc, Int.mul_comm D1 (k - 1), Int.mul_assoc]
  rw [hL1, hL2, hR, h1, h2]
  omega
