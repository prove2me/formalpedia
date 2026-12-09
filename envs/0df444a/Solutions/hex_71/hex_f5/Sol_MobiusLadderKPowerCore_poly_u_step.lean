-- Prove2me | solution 1 for MobiusLadderKPowerCore.poly_u_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:25:12.088545+00:00
-- url     : https://prove2.me/submissions/66ee8dcf-1555-4972-9585-b822337ec0d7

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (h p : Int) :
    6 * ((h + 2 * p) * (h + p)) - h * p = (3 * h + 4 * p) * (2 * h + 3 * p) := by
  have c2 : (2 * p) * h = 2 * (h * p) := by rw [Int.mul_assoc, Int.mul_comm p h]
  have c3 : (2 * p) * p = 2 * (p * p) := Int.mul_assoc _ _ _
  have c4 : (3 * h) * (2 * h) = 6 * (h * h) := by
    rw [Int.mul_assoc, Int.mul_left_comm h 2 h, ← Int.mul_assoc]; rfl
  have c5 : (3 * h) * (3 * p) = 9 * (h * p) := by
    rw [Int.mul_assoc, Int.mul_left_comm h 3 p, ← Int.mul_assoc]; rfl
  have c6 : (4 * p) * (2 * h) = 8 * (h * p) := by
    rw [Int.mul_assoc, Int.mul_left_comm p 2 h, ← Int.mul_assoc, Int.mul_comm p h]; rfl
  have c7 : (4 * p) * (3 * p) = 12 * (p * p) := by
    rw [Int.mul_assoc, Int.mul_left_comm p 3 p, ← Int.mul_assoc]; rfl
  simp only [Int.add_mul, Int.mul_add, c2, c3, c4, c5, c6, c7]
  omega
