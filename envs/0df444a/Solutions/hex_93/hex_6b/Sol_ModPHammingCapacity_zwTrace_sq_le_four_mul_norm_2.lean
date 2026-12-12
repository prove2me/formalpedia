-- Prove2me | solution 2 for ModPHammingCapacity.zwTrace_sq_le_four_mul_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:54:45.108696+00:00
-- url     : https://prove2.me/submissions/48430f00-c827-4729-bd0b-313549824ae1

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_97.hex_db.Thm_ModPHammingCapacity_int_sq_nonneg

open ModPHammingCapacity

theorem solution (z : Int × Int) :
    zwTrace z * zwTrace z ≤ 4 * zwNorm z := by
  rcases z with ⟨a, b⟩
  simp only [zwTrace, zwNorm]
  have hsq : 0 ≤ 3 * (b * b) := by
    have := int_sq_nonneg b; omega
  have hid : (2 * a - b) * (2 * a - b) + 3 * (b * b) = 4 * (a * a - a * b + b * b) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add]
    have h1 : 2 * a * (2 * a) = 4 * (a * a) := by
      rw [Int.mul_assoc, Int.mul_left_comm a 2 a, ← Int.mul_assoc]; rfl
    have h2 : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
    have h3 : b * (2 * a) = 2 * (a * b) := by
      rw [Int.mul_comm b (2 * a), h2]
    rw [h1, h2, h3]
    omega
  omega
