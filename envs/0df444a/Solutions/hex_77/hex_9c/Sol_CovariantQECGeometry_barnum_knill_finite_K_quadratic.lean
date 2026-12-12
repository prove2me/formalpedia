-- Prove2me | solution 1 for CovariantQECGeometry.barnum_knill_finite_K_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:55:30.456941+00:00
-- url     : https://prove2.me/submissions/2551b636-a01e-4e6d-9304-1e1d7ddb55ea

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (K p q : Int) :
    q ^ 2 * (K ^ 2 - 1) - (p ^ 2 * (K ^ 2 - 1) + (q - p) ^ 2)
    = (q - p) * (2 * q * (K ^ 2 - 1) - K ^ 2 * (q - p)) := by
  grind
