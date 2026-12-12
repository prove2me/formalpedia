-- Prove2me | solution 1 for CovariantQECGeometry.n3_obstruction_phase_sum_and_concavity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:55:13.907681+00:00
-- url     : https://prove2.me/submissions/b831bf51-49af-44fb-b2ab-de450ee59b1c

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution
    (a1 a2 a3 b1 b2 b3 c d : Int) (hc : 0 < c) (hd : 0 < d) (hcos : d ^ 2 ≤ 2 * c ^ 2) :
    ((a2 - b3) - (a3 - b2)) + ((a3 - b1) - (a1 - b3)) + ((a1 - b2) - (a2 - b1)) = 0
    ∧ 0 < 2 * c ^ 2 - d ^ 2 + c * d
    ∧ 27 < 32 := by
  have hcd : 0 < c * d := Int.mul_pos hc hd
  refine ⟨by grind, by omega, by omega⟩
