-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.G8.global_character_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:41:52.451329+00:00
-- url     : https://prove2.me/submissions/9866a883-550e-44af-ad69-4a2a02faaeb6

import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfFiniteInputs
import Definitions.hex_bd.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_FinLevelHolds
import Definitions.hex_57.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterHolds
import Theorems.hex_e9.hex_d8.Thm_PositivityTheory_Rg_BcB_G8_Fin_finHalf_holds
import Theorems.hex_c0.hex_07.Thm_PositivityTheory_Rg_BcB_G8_Fin_finLevel_holds
import Theorems.hex_39.hex_3c.Thm_PositivityTheory_Rg_BcB_G8_Fin_kfOC_holds
import Theorems.hex_82.hex_59.Thm_PositivityTheory_Rg_BcB_G8_global_character_of_finite_inputs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
namespace PositivityTheory.Rg.BcB.G8
theorem _root_.solution : G4 := global_character_of_finite_inputs Fin.kfOC_holds Fin.finLevel_holds Fin.finHalf_holds
end PositivityTheory.Rg.BcB.G8
