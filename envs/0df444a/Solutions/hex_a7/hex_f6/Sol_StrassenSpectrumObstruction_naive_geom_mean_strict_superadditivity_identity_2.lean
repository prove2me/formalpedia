-- Prove2me | solution 2 for StrassenSpectrumObstruction.naive_geom_mean_strict_superadditivity_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:45:33.100065+00:00
-- url     : https://prove2.me/submissions/887bbd0c-63b0-4d14-a5b7-3e41ff97c50a

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP
import Theorems.hex_97.hex_3c.Thm_StrassenSpectrumObstruction_mul_reassoc4

open StrassenSpectrumObstruction

theorem solution (a1 b1 a2 b2 : Int) :
    ((a1 + a2) * (b1 + b2) - a1 * b1 - a2 * b2) ^ 2 - 4 * (a1 * b1) * (a2 * b2) =
      (a1 * b2 - a2 * b1) ^ 2 := by
  have h1 : (a1 + a2) * (b1 + b2) - a1 * b1 - a2 * b2 = a1 * b2 + a2 * b1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [h1]
  have hsq : ∀ x y : Int, (x + y) ^ 2 - 4 * (x * y) = (x - y) ^ 2 := by
    intro x y
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_comm y x]
    omega
  have hprod : (a1 * b2) * (a2 * b1) = (a1 * b1) * (a2 * b2) := by
    rw [mul_reassoc4, Int.mul_comm b2 b1, mul_reassoc4]
  rw [Int.mul_assoc 4, ← hprod]
  exact hsq (a1 * b2) (a2 * b1)
