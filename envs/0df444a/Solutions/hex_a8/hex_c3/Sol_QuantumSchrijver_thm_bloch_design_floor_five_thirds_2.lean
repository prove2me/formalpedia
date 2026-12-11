-- Prove2me | solution 2 for QuantumSchrijver.thm_bloch_design_floor_five_thirds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:45:35.032661+00:00
-- url     : https://prove2.me/submissions/edf7522d-8234-4336-af13-8ab6cad9be8b

import Theorems.hex_52.hex_a9.Thm_QuantumSchrijver_sq_nonneg

open QuantumSchrijver

theorem solution (x y z : Int) :
    (x + y + z) * (x + y + z) ≤ 3 * (x * x + y * y + z * z) := by
  have h1 := sq_nonneg (x - y)
  have h2 := sq_nonneg (y - z)
  have h3 := sq_nonneg (z - x)
  have hid : 3 * (x * x + y * y + z * z) - (x + y + z) * (x + y + z) =
      (x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x) := by
    have c1 : y * x = x * y := Int.mul_comm y x
    have c2 : z * y = y * z := Int.mul_comm z y
    have c3 : z * x = x * z := Int.mul_comm z x
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, c1, c2, c3]
    omega
  omega
