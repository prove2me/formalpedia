-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.MatchAll.hM3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:57:39.358505+00:00
-- url     : https://prove2.me/submissions/828edbe5-3f4f-4a22-ad64-1d9632a5f9dc

import Definitions.hex_05.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_MatchAll
import Definitions.hex_1a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceSubgroupIndicatorWeight
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTwistedConstantTermMatches
import Definitions.hex_8a.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_HM2
import Theorems.hex_03.hex_44.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M3
import Theorems.hex_d3.hex_53.Thm_GlobalTheory_BCT_SplitCtMatch_match_ctMu_of_isSplitAt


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
theorem _root_.solution : M3 := @GlobalTheory.BCT.SplitCtMatch.match_ctMu_of_isSplitAt
end PositivityTheory.Rg.BcB.F.MatchAll
