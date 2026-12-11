-- Prove2me | solution 1 for QuantumKExtendibility.td_phase_boundary_double_root
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:33:31.971394+00:00
-- url     : https://prove2.me/submissions/ffa82f76-1120-4a79-bd6e-a863fbc26b18

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (k P D : Int) :
    4 * (k * k) * (P * (D - P)) - 4 * k * (k - 1) * (D * (D - P)) - D * D =
      -((2 * k * P - (2 * k - 1) * D) * (2 * k * P - (2 * k - 1) * D)) := by
  have hA : 4 * (k * k) * (P * (D - P)) = 4 * (k * k * P * D) - 4 * (k * k * P * P) := by
    rw [Int.mul_sub, Int.mul_sub]
    have h1 : 4 * (k * k) * (P * D) = 4 * (k * k * P * D) := by ac_rfl
    have h2 : 4 * (k * k) * (P * P) = 4 * (k * k * P * P) := by ac_rfl
    rw [h1, h2]
  have hB : 4 * k * (k - 1) * (D * (D - P)) =
      4 * (k * k * D * D) - 4 * (k * k * P * D) - 4 * (k * D * D) + 4 * (k * P * D) := by
    rw [Int.mul_sub (4 * k), Int.mul_one, Int.sub_mul, Int.mul_sub D, Int.mul_sub, Int.mul_sub]
    have h1 : 4 * k * k * (D * D) = 4 * (k * k * D * D) := by ac_rfl
    have h2 : 4 * k * k * (D * P) = 4 * (k * k * P * D) := by ac_rfl
    have h3 : 4 * k * (D * D) = 4 * (k * D * D) := by ac_rfl
    have h4 : 4 * k * (D * P) = 4 * (k * P * D) := by ac_rfl
    rw [h1, h2, h3, h4]; omega
  have hC : (2 * k * P - (2 * k - 1) * D) * (2 * k * P - (2 * k - 1) * D) =
      4 * (k * k * P * P) - 8 * (k * k * P * D) + 4 * (k * P * D) +
      4 * (k * k * D * D) - 4 * (k * D * D) + D * D := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : 2 * k * P * (2 * k * P) = 4 * (k * k * P * P) := by
      have h4 : (2 : Int) * 2 = 4 := rfl
      calc 2 * k * P * (2 * k * P) = (2 * 2) * (k * k * P * P) := by ac_rfl
        _ = 4 * (k * k * P * P) := by rw [h4]
    have h2 : 2 * k * P * ((2 * k - 1) * D) = 4 * (k * k * P * D) - 2 * (k * P * D) := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
      have ha : 2 * k * P * (2 * k * D) = 4 * (k * k * P * D) := by
        have h4 : (2 : Int) * 2 = 4 := rfl
        calc 2 * k * P * (2 * k * D) = (2 * 2) * (k * k * P * D) := by ac_rfl
          _ = 4 * (k * k * P * D) := by rw [h4]
      have hb : 2 * k * P * D = 2 * (k * P * D) := by ac_rfl
      rw [ha, hb]
    have h3 : (2 * k - 1) * D * (2 * k * P) = 2 * k * P * ((2 * k - 1) * D) := Int.mul_comm _ _
    have h4 : (2 * k - 1) * D * ((2 * k - 1) * D) =
        4 * (k * k * D * D) - 4 * (k * D * D) + D * D := by
      rw [Int.sub_mul, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have ha : 2 * k * D * (2 * k * D) = 4 * (k * k * D * D) := by
        have h4c : (2 : Int) * 2 = 4 := rfl
        calc 2 * k * D * (2 * k * D) = (2 * 2) * (k * k * D * D) := by ac_rfl
          _ = 4 * (k * k * D * D) := by rw [h4c]
      have hb : 2 * k * D * D = 2 * (k * D * D) := by ac_rfl
      have hc : D * (2 * k * D) = 2 * (k * D * D) := by ac_rfl
      rw [ha, hb, hc]; omega
    rw [h1, h3, h2, h4]; omega
  rw [hA, hB, hC]
  omega
