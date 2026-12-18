-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_BcB_F_MatchAll_matchLMWord__47071429a92f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:07:04.670487+00:00
-- url     : https://prove2.me/submissions/ab6457a6-8aba-4e95-8985-f5c15255aca5

import Definitions.hex_05.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_MatchAll
import Definitions.hex_1a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceSubgroupIndicatorWeight
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTwistedConstantTermMatches
import Definitions.hex_8a.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_HM2
import Theorems.hex_64.hex_16.Thm_PositivityTheory_Rg_BcB_F_MatchAll_hM3
import Theorems.hex_e1.hex_c1.Thm_PositivityTheory_Rg_BcB_F_MatchAll_matchLMWord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.MatchAll
open PositivityTheory.Rg.Bc.ArchbcB.B
namespace PositivityTheory.Rg.BcB.F.MatchAll
theorem _root_.solution : MLM.MatchLMWord := matchLMWord hM3
end PositivityTheory.Rg.BcB.F.MatchAll
