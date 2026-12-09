-- Prove2me | solution 1 for YangMillsClassGapCore.su2Casimir4_early_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:33:49.812702+00:00
-- url     : https://prove2.me/submissions/b5527446-84cb-4cc6-b40c-29c1c6623d00

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution :
    su2Casimir4 0 = 0 ∧ su2Casimir4 1 = 3 ∧ su2Casimir4 2 = 8 ∧ su2Casimir4 3 = 15 := by
  decide
