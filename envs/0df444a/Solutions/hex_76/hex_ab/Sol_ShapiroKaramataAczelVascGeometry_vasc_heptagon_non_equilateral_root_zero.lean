-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.vasc_heptagon_non_equilateral_root_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:13:14.252056+00:00
-- url     : https://prove2.me/submissions/a31e2d64-5957-4f01-bead-f0d412a362dd

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (t : Int) :
    let a := t ^ 2 + t + 1;
    let b := 4 - t ^ 2;
    let c := 2 - t;
    let p7 := t ^ 3 + t ^ 2 - 2 * t - 1;
    (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 3 * (a ^ 3 * b + b ^ 3 * c + c ^ 3 * a)
      = 7 * (t ^ 2 + 3) * p7 ^ 2 ∧
    a ^ 2 - b ^ 2 - a * b + 2 * b * c - c * a = (t + 5) * p7 ∧
    b ^ 2 - c ^ 2 - b * c + 2 * c * a - a * b = (2 * t - 4) * p7 ∧
    c ^ 2 - a ^ 2 - c * a + 2 * a * b - b * c = (-3 * t - 1) * p7 := by
  intro a b c p7
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
