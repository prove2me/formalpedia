-- Prove2me | solution 1 for ThresholdTwinSNFCore.pell_showcase_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:41:11.351746+00:00
-- url     : https://prove2.me/submissions/b69d3a1f-b0af-4d3f-9603-75a112af1842

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution :
    pell 0 = 0 ∧ pell 1 = 1 ∧ pell 5 = 29 ∧ pell 7 = 169 := by
  decide
