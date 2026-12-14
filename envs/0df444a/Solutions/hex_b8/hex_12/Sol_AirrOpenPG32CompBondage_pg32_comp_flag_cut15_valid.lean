-- Prove2me | solution 1 for AirrOpenPG32CompBondage.pg32_comp_flag_cut15_valid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-14T06:18:00.970867+00:00
-- url     : https://prove2.me/submissions/f1560396-e874-4986-b42d-b8faf2f76afc

import Definitions.hex_01.hex_dc.Def_AirrOpenPG32CompBondage

open AirrOpenPG32CompBondage

theorem solution :
    isValidCut flagCut15 ∧ flagCut15.length = 15 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · decide
  · intro e he
    revert e he
    decide
  · decide
