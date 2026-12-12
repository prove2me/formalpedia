-- Prove2me | solution 1 for FiniteFreeRootGaps.degree4_counterexample_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:16:49.811063+00:00
-- url     : https://prove2.me/submissions/ac92a8a0-cd74-44e2-a5bf-b084dcd869a4

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution :
    (2 * 27 + 2 * 25 = 8 * 13) ∧
    (25 * 6 - 4 * 13 = 49 * 2) ∧
    (8 * 8 * 3 < 14 * 14) := by
  decide
