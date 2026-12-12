-- Prove2me | solution 1 for CovariantQECGeometry.dicke_reference_m1_orbit_marginal_invariance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:57:54.672977+00:00
-- url     : https://prove2.me/submissions/434d8ae9-0ff0-4f8a-b4d4-8064ce4b5c3f

import Mathlib
import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (M : Int) :
    (M - 1) * (2 * M + 1) + (M + 1) = 2 * M ^ 2
    ∧ (2 * M + 1) + 0 = (M + 1) + M
    ∧ (2 * M + 1) - 2 * M = 1 := by
  refine ⟨by ring, by ring, by ring⟩
