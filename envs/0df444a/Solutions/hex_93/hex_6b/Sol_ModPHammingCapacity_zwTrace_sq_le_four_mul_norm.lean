-- Prove2me | solution 1 for ModPHammingCapacity.zwTrace_sq_le_four_mul_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:22:18.838936+00:00
-- url     : https://prove2.me/submissions/82e35b4a-89d1-41e0-abf6-81740fe99089

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (z : Int × Int) :
    zwTrace z * zwTrace z ≤ 4 * zwNorm z := by
  unfold zwTrace zwNorm
  nlinarith [sq_nonneg z.2]
