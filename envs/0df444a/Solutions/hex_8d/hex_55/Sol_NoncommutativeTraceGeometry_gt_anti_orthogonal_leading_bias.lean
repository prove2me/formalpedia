-- Prove2me | solution 1 for NoncommutativeTraceGeometry.gt_anti_orthogonal_leading_bias
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:19:45.76546+00:00
-- url     : https://prove2.me/submissions/2ae0eeef-04f3-4b8f-b317-405471f92015

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_90.hex_7a.Thm_NoncommutativeTraceGeometry_sq_pos

open NoncommutativeTraceGeometry

theorem solution (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0) :
    6 * (a ^ 2 + b ^ 2) ^ 2 - (6 * a ^ 4 + 6 * b ^ 4 + 5 * a ^ 2 * b ^ 2) = 7 * a ^ 2 * b ^ 2 ∧
    0 < 6 * (a ^ 2 + b ^ 2) ^ 2 - (6 * a ^ 4 + 6 * b ^ 4 + 5 * a ^ 2 * b ^ 2) := by
  have hid : 6 * (a ^ 2 + b ^ 2) ^ 2 - (6 * a ^ 4 + 6 * b ^ 4 + 5 * a ^ 2 * b ^ 2) = 7 * a ^ 2 * b ^ 2 := by
    grind
  have ha2 : 0 < a ^ 2 := by
    rcases Int.lt_or_gt_of_ne ha with hlt | hgt
    · have : a ^ 2 = (-a) ^ 2 := by grind
      rw [this]; exact sq_pos (by omega)
    · exact sq_pos hgt
  have hb2 : 0 < b ^ 2 := by
    rcases Int.lt_or_gt_of_ne hb with hlt | hgt
    · have : b ^ 2 = (-b) ^ 2 := by grind
      rw [this]; exact sq_pos (by omega)
    · exact sq_pos hgt
  have hprod : 0 < a ^ 2 * b ^ 2 := Int.mul_pos ha2 hb2
  have h7 : 7 * a ^ 2 * b ^ 2 = 7 * (a ^ 2 * b ^ 2) := by grind
  exact ⟨hid, by omega⟩
