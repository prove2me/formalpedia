-- Prove2me | solution 1 for CommutatorEuler.weyl_ratio_j4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:16:11.435207+00:00
-- url     : https://prove2.me/submissions/dda11b4c-3208-4a31-930f-155b121bf43e

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (d : Int) :
    (d + 2) * (5 * (d * d * (d - 7) * (d - 2) * (d - 2) * (d - 1) * (d - 1) * (d + 1))) =
    5 * (d - 2) * (d * d * (d - 7) * (d - 2) * (d - 1) * (d - 1) * (d + 1) * (d + 2)) := by
  ac_rfl
