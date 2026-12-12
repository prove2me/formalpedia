-- Prove2me | solution 2 for CovariantQECGeometry.dicke_reference_m1_orbit_marginal_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:59:24.985135+00:00
-- url     : https://prove2.me/submissions/94721dae-0a05-48d2-88c5-84aa27166495

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (M : Int) :
    (M - 1) * (2 * M + 1) + (M + 1) = 2 * M ^ 2
    ∧ (2 * M + 1) + 0 = (M + 1) + M
    ∧ (2 * M + 1) - 2 * M = 1 := by
  grind
