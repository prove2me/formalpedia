-- Prove2me | solution 2 for FunctionalBatchCodes.T18_concrete_even_q_parameters
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:19:08.886041+00:00
-- url     : https://prove2.me/submissions/c38ad0e1-4035-4b44-bc17-29af54947095

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution :
    projCount 4 2 = 5 ∧ 2 * projCount 4 2 = 10 ∧
    projCount 4 3 = 21 ∧ 2 * projCount 4 3 = 42 ∧
    projCount 8 3 = 73 ∧ 2 * projCount 8 3 = 146 ∧
    projCount 4 4 = 85 ∧ 2 * projCount 4 4 = 170 := by
  decide
