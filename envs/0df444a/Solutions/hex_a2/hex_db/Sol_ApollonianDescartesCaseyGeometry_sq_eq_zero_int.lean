-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.sq_eq_zero_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:12:41.801162+00:00
-- url     : https://prove2.me/submissions/ade8a181-9f9c-48bb-a287-5ef6d4f1ddd1

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution {x : Int} (h : x ^ 2 = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have hpos : 0 < x ^ 2 := by
      have hsq : x ^ 2 = x * x := by grind
      rw [hsq]
      by_cases hlt : 0 < x
      · exact Int.mul_pos hlt hlt
      · have hneg : 0 < -x := by omega
        have hm : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
        have heq : (-x) * (-x) = x * x := by grind
        omega
    omega
