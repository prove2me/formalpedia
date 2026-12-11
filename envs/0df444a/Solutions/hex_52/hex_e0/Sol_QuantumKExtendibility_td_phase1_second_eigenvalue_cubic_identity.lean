-- Prove2me | solution 1 for QuantumKExtendibility.td_phase1_second_eigenvalue_cubic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:32:58.100075+00:00
-- url     : https://prove2.me/submissions/6b01ec52-8cf4-4466-aa89-1ec077727ded

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (k : Int) :
    (2 * k - 1) * ((k + 1) * (k + 1)) - (3 * k - 1) * (3 * k - 1) =
      2 * ((k - 1) * (k - 1) * (k - 1)) := by
  have h1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (2 * k - 1) * (k * k + 2 * k + 1) = 2 * (k * k * k) + 3 * (k * k) - 1 := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_one]
    have ha : 2 * k * (k * k) = 2 * (k * k * k) := by ac_rfl
    have hb : 2 * k * (2 * k) = 4 * (k * k) := by
      have : (2 : Int) * 2 = 4 := rfl
      calc 2 * k * (2 * k) = (2 * 2) * (k * k) := by ac_rfl
        _ = 4 * (k * k) := by rw [this]
    rw [ha, hb]; omega
  have h3 : (3 * k - 1) * (3 * k - 1) = 9 * (k * k) - 6 * k + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    have : 3 * k * (3 * k) = 9 * (k * k) := by
      have h9 : (3 : Int) * 3 = 9 := rfl
      calc 3 * k * (3 * k) = (3 * 3) * (k * k) := by ac_rfl
        _ = 9 * (k * k) := by rw [h9]
    rw [this]; omega
  have h4 : (k - 1) * (k - 1) * (k - 1) = k * k * k - 3 * (k * k) + 3 * k - 1 := by
    have hsq : (k - 1) * (k - 1) = k * k - 2 * k + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
    rw [hsq, Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]
    have : 2 * k * k = 2 * (k * k) := by ac_rfl
    rw [this]; omega
  rw [h1, h2, h3, h4]
  omega
