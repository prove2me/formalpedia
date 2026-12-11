-- Prove2me | solution 2 for QuantumBiologicalClocks.T27_n3_symmetric_tridiag_ceiling_92_43
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:18:55.918876+00:00
-- url     : https://prove2.me/submissions/49ec2cca-78df-442b-8d3d-cdd973bf8d63

import Theorems.hex_d1.hex_e1.Thm_QuantumBiologicalClocks_mul_add_sq
import Theorems.hex_6c.hex_31.Thm_QuantumBiologicalClocks_mul_sub_sq

open QuantumBiologicalClocks

theorem solution (x : Int) :
    92 * (44 * (x * x) - 2 * x + 1) - 43 * ((6 * x + 1) * (6 * x + 1))
      = (50 * x - 7) * (50 * x - 7) := by
  rw [mul_add_sq (6 * x) 1, mul_sub_sq (50 * x) 7]
  have a1 : (6 * x) * (6 * x) = 36 * (x * x) := by
    rw [Int.mul_assoc, Int.mul_left_comm x 6 x, ← Int.mul_assoc]; rfl
  have a2 : (50 * x) * (50 * x) = 2500 * (x * x) := by
    rw [Int.mul_assoc, Int.mul_left_comm x 50 x, ← Int.mul_assoc]; rfl
  have a3 : 43 * (36 * (x * x) + 2 * (6 * x) * 1 + 1 * 1)
      = 1548 * (x * x) + 516 * x + 43 := by
    rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc 43 36 (x * x)]; omega
  have a4 : 92 * (44 * (x * x) - 2 * x + 1) = 4048 * (x * x) - 184 * x + 92 := by
    rw [Int.mul_add, Int.mul_sub, ← Int.mul_assoc 92 44 (x * x)]; omega
  rw [a1]
  omega
