-- Prove2me | solution 2 for FunctionalBatchCodes.T09_char2_sum_zero_repair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:18:29.445544+00:00
-- url     : https://prove2.me/submissions/f70f5902-6014-468e-9a2b-c9522638169e

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution :
    ∀ rest ah : Fin 4,
      let S := f4Add rest ah
      let ah' := f4Add ah S
      f4Add rest ah' = 0 := by
  decide
