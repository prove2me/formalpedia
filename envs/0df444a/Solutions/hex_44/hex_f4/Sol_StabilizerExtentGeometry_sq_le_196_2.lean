-- Prove2me | solution 2 for StabilizerExtentGeometry.sq_le_196
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:06:29.812504+00:00
-- url     : https://prove2.me/submissions/746f42c1-20fc-4f7f-86ef-b85e3b06525c

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution (z : Int) (hlo : -14 ≤ z) (hhi : z ≤ 14) : z * z ≤ 196 := by
  have h1 : 0 ≤ (14 - z) * (14 + z) := Int.mul_nonneg (by omega) (by omega)
  have h2 : (14 - z) * (14 + z) = 196 - z * z := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm z 14]
    omega
  omega
