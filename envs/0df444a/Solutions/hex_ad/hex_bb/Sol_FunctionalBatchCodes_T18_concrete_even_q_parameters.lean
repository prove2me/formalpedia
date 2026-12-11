-- Prove2me | solution 1 for FunctionalBatchCodes.T18_concrete_even_q_parameters
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:15:53.838559+00:00
-- url     : https://prove2.me/submissions/5f2ca5ec-e381-4aec-bfce-1c237d8f9940

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution :
    projCount 4 2 = 5 ∧ 2 * projCount 4 2 = 10 ∧
    projCount 4 3 = 21 ∧ 2 * projCount 4 3 = 42 ∧
    projCount 8 3 = 73 ∧ 2 * projCount 8 3 = 146 ∧
    projCount 4 4 = 85 ∧ 2 * projCount 4 4 = 170 := by
  simp [projCount]
