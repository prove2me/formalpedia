-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm15_inv_cube_strict_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:35:57.934425+00:00
-- url     : https://prove2.me/submissions/87e5122e-8b96-4103-ae79-3b20d9240c96

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (t1 t2 : Int) (h1 : 0 < t1) (h2 : 0 < t2) (hlt : t1 < t2) :
    t1 * t1 * t1 < t2 * t2 * t2 := by
  have hsq : t1 * t1 < t2 * t2 := by
    have ha : t1 * t1 < t1 * t2 := Int.mul_lt_mul_of_pos_left hlt h1
    have hb : t1 * t2 < t2 * t2 := Int.mul_lt_mul_of_pos_right hlt h2
    omega
  have hc : t1 * t1 * t1 < t1 * t1 * t2 :=
    Int.mul_lt_mul_of_pos_left hlt (Int.mul_pos h1 h1)
  have hd : t1 * t1 * t2 < t2 * t2 * t2 :=
    Int.mul_lt_mul_of_pos_right hsq h2
  omega
