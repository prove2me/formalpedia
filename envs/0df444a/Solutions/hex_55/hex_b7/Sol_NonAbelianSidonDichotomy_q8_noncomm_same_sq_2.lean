-- Prove2me | solution 2 for NonAbelianSidonDichotomy.q8_noncomm_same_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:02:08.070525+00:00
-- url     : https://prove2.me/submissions/9933d091-caf9-4a7a-975b-c10169912b35

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution :
    ∀ q1 q2 : Fin 8, q8Ops.mul q1 q2 ≠ q8Ops.mul q2 q1 → q8Ops.mul q1 q1 = q8Ops.mul q2 q2 := by
  decide
