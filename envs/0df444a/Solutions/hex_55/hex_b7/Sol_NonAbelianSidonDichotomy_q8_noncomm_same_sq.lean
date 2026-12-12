-- Prove2me | solution 1 for NonAbelianSidonDichotomy.q8_noncomm_same_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:48:08.608202+00:00
-- url     : https://prove2.me/submissions/eed2778c-25d5-4a82-a94d-c2ec864729fc

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy
theorem solution : ∀ q1 q2 : Fin 8, q8Ops.mul q1 q2 ≠ q8Ops.mul q2 q1 → q8Ops.mul q1 q1 = q8Ops.mul q2 q2 := by
  decide
