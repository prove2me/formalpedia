-- Prove2me | solution 2 for SphericalTomaszewskiAll24.thm3_hadamard_c6_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:51:06.885989+00:00
-- url     : https://prove2.me/submissions/7458532a-d7cb-47e8-9cc8-e2070726d98a

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution (d : Int) :
    -(d * d) + 3 * d * (d + 4) - 2 * (d + 2) * (d + 4) = -16 := by
  have h1 : 3 * d * (d + 4) = 3 * (d * d) + 12 * d := by
    rw [Int.mul_add, Int.mul_assoc]
    omega
  have h2 : 2 * (d + 2) * (d + 4) = 2 * (d * d) + 12 * d + 16 := by
    have ha : 2 * (d + 2) = 2 * d + 4 := by omega
    rw [ha, Int.add_mul, Int.mul_add, Int.mul_add]
    have hb : 2 * d * d = 2 * (d * d) := Int.mul_assoc 2 d d
    omega
  rw [h1, h2]
  omega
