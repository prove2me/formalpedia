-- Prove2me | solution 1 for CovariantQECGeometry.untwisted_dicke_m1_exact_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:54:40.587508+00:00
-- url     : https://prove2.me/submissions/73cdbacb-3f7d-4da2-8e4a-62c316679c66

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (k : Int) (hk : 1 ≤ k) :
    (2 * k + 1) ^ 2 - 4 * k * (k + 1) = 1
    ∧ 3 * (2 * k + 1) - (6 * k + 2) = 1
    ∧ 0 < 8 * (2 * k + 1) := by
  refine ⟨by grind, by grind, by omega⟩
