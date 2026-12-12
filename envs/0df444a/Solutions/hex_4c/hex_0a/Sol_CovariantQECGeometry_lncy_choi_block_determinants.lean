-- Prove2me | solution 1 for CovariantQECGeometry.lncy_choi_block_determinants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:57:27.489012+00:00
-- url     : https://prove2.me/submissions/77676830-4cbb-4504-bc90-15697b24eb76

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (g : Int) :
    let a00_2 := 1 + (1 - g) ^ 4
    let ap0_2 := g ^ 2 * (1 - g) ^ 2
    let b00 := (1 - g) ^ 2
    let bp0 := g ^ 2
    let c_p0_sq_2 := g ^ 2
    let c_0p_sq_2 := g ^ 2 * (1 - g) ^ 4
    ap0_2 * b00 - c_0p_sq_2 = 0
    ∧ a00_2 * bp0 - c_p0_sq_2 = g ^ 2 * (1 - g) ^ 4 := by
  grind
