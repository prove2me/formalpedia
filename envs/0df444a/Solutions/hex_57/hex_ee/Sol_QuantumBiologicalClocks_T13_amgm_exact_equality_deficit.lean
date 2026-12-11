-- Prove2me | solution 1 for QuantumBiologicalClocks.T13_amgm_exact_equality_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:15:29.278716+00:00
-- url     : https://prove2.me/submissions/69d4efbc-b24f-4b67-92a4-aeb93b3a8e87

import Theorems.hex_d1.hex_e1.Thm_QuantumBiologicalClocks_mul_add_sq
import Theorems.hex_6c.hex_31.Thm_QuantumBiologicalClocks_mul_sub_sq

open QuantumBiologicalClocks

theorem solution (a y : Int) :
    (1 + a + y) * (1 + a + y) - 4 * (1 + a) * y = (y - (1 + a)) * (y - (1 + a)) := by
  rw [mul_add_sq (1 + a) y, mul_sub_sq y (1 + a)]
  have h1 : 2 * (1 + a) * y = 2 * ((1 + a) * y) := Int.mul_assoc 2 (1 + a) y
  have h2 : 4 * (1 + a) * y = 4 * ((1 + a) * y) := Int.mul_assoc 4 (1 + a) y
  have h3 : 2 * y * (1 + a) = 2 * ((1 + a) * y) := by
    rw [Int.mul_assoc, Int.mul_comm y (1 + a)]
  omega
