-- Prove2me | solution 1 for HigherDimSparseRulers.exponential_nontensorizability_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:40:15.509225+00:00
-- url     : https://prove2.me/submissions/bc0f8e9c-ba73-4bd1-a0ff-272d24ce8c11

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution :
    2 * (1000 : Nat) ^ 4 < (1217 : Nat) ^ 4 := by
  decide
