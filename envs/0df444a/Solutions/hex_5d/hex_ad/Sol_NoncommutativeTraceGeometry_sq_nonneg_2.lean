-- Prove2me | solution 2 for NoncommutativeTraceGeometry.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:15:01.223533+00:00
-- url     : https://prove2.me/submissions/c5cada08-e5f7-4128-b732-c51a7e6a6282

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution (a : Int) : 0 ≤ a ^ 2 := by
  have h : a ^ 2 = a * a := by grind
  rw [h]
  rcases Int.le_total 0 a with ha | ha
  · exact Int.mul_nonneg ha ha
  · have hneg : (-a) * (-a) = a * a := by grind
    rw [← hneg]
    exact Int.mul_nonneg (by omega) (by omega)
