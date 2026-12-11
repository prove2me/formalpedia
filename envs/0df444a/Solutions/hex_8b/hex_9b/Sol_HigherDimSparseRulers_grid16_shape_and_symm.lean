-- Prove2me | solution 1 for HigherDimSparseRulers.grid16_shape_and_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:41:56.870271+00:00
-- url     : https://prove2.me/submissions/abe1a200-a0a4-4abc-b88d-c626096433ba

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution :
    grid16.length = 16 ∧ grid16.all (fun r => r.length == 16 && r == r.reverse) = true :=
  ⟨rfl, rfl⟩
