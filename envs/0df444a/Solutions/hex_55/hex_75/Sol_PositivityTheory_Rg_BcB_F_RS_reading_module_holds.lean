-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.RS.reading_module_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:10:33.875485+00:00
-- url     : https://prove2.me/submissions/5973560d-72cd-4e2f-aa85-c777b2586b5a

import Definitions.hex_0f.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_ReadSplitOfJoin
import Definitions.hex_97.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_OfEqOfLocComp
import Definitions.hex_05.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_ReadingModuleHolds
import Theorems.hex_57.hex_8c.Thm_PositivityTheory_Rg_BcB_F_RS_join_module_holds
import Theorems.hex_83.hex_85.Thm_PositivityTheory_Rg_BcB_F_RS_readMod_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
namespace PositivityTheory.Rg.BcB.F.RS
theorem _root_.solution : ReadMod := readMod_of join_module_holds
end PositivityTheory.Rg.BcB.F.RS
