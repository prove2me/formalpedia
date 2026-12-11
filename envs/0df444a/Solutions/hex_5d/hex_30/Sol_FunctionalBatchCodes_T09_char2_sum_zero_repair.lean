-- Prove2me | solution 1 for FunctionalBatchCodes.T09_char2_sum_zero_repair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:16:33.761544+00:00
-- url     : https://prove2.me/submissions/c3eb3c3a-b123-4a90-8d81-b9e3291f00d3

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution :
    ∀ rest ah : Fin 4,
      let S := f4Add rest ah
      let ah' := f4Add ah S
      f4Add rest ah' = 0 := by
  decide
