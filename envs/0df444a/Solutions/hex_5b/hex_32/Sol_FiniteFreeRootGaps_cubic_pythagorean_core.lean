-- Prove2me | solution 1 for FiniteFreeRootGaps.cubic_pythagorean_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:14:34.883913+00:00
-- url     : https://prove2.me/submissions/1f5d8ea8-4ee0-4bb3-b52f-f724407a7028

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7
import Theorems.hex_8e.hex_45.Thm_FiniteFreeRootGaps_int_le_of_sq_le_sq
import Theorems.hex_c9.hex_cf.Thm_FiniteFreeRootGaps_int_mul_le_mul_of_nonneg
import Theorems.hex_68.hex_46.Thm_FiniteFreeRootGaps_int_sq_nonneg

open FiniteFreeRootGaps

theorem solution (u1 u2 v1 v2 B1 B2 : Int)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2)
    (hB1 : B1 * B1 ≤ u1 * u1 * v1) (hB2 : B2 * B2 ≤ u2 * u2 * v2) :
    (B1 + B2) * (B1 + B2) ≤ (u1 + u2) * (u1 + u2) * (v1 + v2) := by
  have huv_nn : 0 ≤ u1 * u2 * (v1 + v2) :=
    Int.mul_nonneg (Int.mul_nonneg hu1 hu2) (by omega)
  have hcross : 2 * (B1 * B2) ≤ u1 * u2 * (v1 + v2) := by
    by_cases hneg : 2 * (B1 * B2) ≤ 0
    · exact Int.le_trans hneg huv_nn
    · have hpos : 0 ≤ 2 * (B1 * B2) := by omega
      apply int_le_of_sq_le_sq hpos huv_nn
      have hsq1 : (2 * (B1 * B2)) * (2 * (B1 * B2)) = 4 * ((B1 * B1) * (B2 * B2)) := by
        have e : (2 * (B1 * B2)) * (2 * (B1 * B2)) = (2 * 2) * ((B1 * B1) * (B2 * B2)) := by ac_rfl
        rw [e]; omega
      have hprod : (B1 * B1) * (B2 * B2) ≤ (u1 * u1 * v1) * (u2 * u2 * v2) :=
        int_mul_le_mul_of_nonneg (int_sq_nonneg B1) (int_sq_nonneg B2) hB1 hB2
      have h4prod : 4 * ((B1 * B1) * (B2 * B2)) ≤ 4 * ((u1 * u1 * v1) * (u2 * u2 * v2)) :=
        Int.mul_le_mul_of_nonneg_left hprod (by omega)
      have hamgm : 4 * (v1 * v2) ≤ (v1 + v2) * (v1 + v2) := by
        have hid : (v1 + v2) * (v1 + v2) - 4 * (v1 * v2) = (v1 - v2) * (v1 - v2) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
              Int.mul_comm v2 v1]
          omega
        have hnn := int_sq_nonneg (v1 - v2)
        omega
      have h4u : 4 * ((u1 * u1 * v1) * (u2 * u2 * v2)) ≤
                 (u1 * u2 * (v1 + v2)) * (u1 * u2 * (v1 + v2)) := by
        have eq1 : 4 * ((u1 * u1 * v1) * (u2 * u2 * v2)) =
                   ((u1 * u2) * (u1 * u2)) * (4 * (v1 * v2)) := by ac_rfl
        have eq2 : (u1 * u2 * (v1 + v2)) * (u1 * u2 * (v1 + v2)) =
                   ((u1 * u2) * (u1 * u2)) * ((v1 + v2) * (v1 + v2)) := by ac_rfl
        rw [eq1, eq2]
        exact Int.mul_le_mul_of_nonneg_left hamgm (int_sq_nonneg (u1 * u2))
      rw [hsq1]
      exact Int.le_trans h4prod h4u
  have hrem : 0 ≤ u1 * u1 * v2 + u2 * u2 * v1 + u1 * u2 * (v1 + v2) := by
    have t1 : 0 ≤ u1 * u1 * v2 := Int.mul_nonneg (int_sq_nonneg u1) hv2
    have t2 : 0 ≤ u2 * u2 * v1 := Int.mul_nonneg (int_sq_nonneg u2) hv1
    omega
  have hlhs : (B1 + B2) * (B1 + B2) = B1 * B1 + B2 * B2 + 2 * (B1 * B2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm B2 B1]; omega
  have hrhs : (u1 + u2) * (u1 + u2) * (v1 + v2) =
      (u1 * u1 * v1 + u2 * u2 * v2 + u1 * u2 * (v1 + v2)) +
      (u1 * u1 * v2 + u2 * u2 * v1 + u1 * u2 * (v1 + v2)) := by
    have husq : (u1 + u2) * (u1 + u2) = u1 * u1 + 2 * (u1 * u2) + u2 * u2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u2 u1]; omega
    rw [husq]
    simp only [Int.add_mul, Int.mul_add]
    have e1 : 2 * (u1 * u2) * v1 = 2 * (u1 * u2 * v1) := by ac_rfl
    have e2 : 2 * (u1 * u2) * v2 = 2 * (u1 * u2 * v2) := by ac_rfl
    rw [e1, e2]; omega
  rw [hlhs, hrhs]
  omega
