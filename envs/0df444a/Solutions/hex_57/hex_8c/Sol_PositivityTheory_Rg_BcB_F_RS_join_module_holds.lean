-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.RS.join_module_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:08:04.856542+00:00
-- url     : https://prove2.me/submissions/3a1ac1aa-d45e-487a-8637-b1ed612deb34

import Definitions.hex_0f.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_ReadSplitOfJoin
import Definitions.hex_97.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_OfEqOfLocComp
import Definitions.hex_05.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_ReadingModuleHolds
import Theorems.hex_d8.hex_d4.Thm_PositivityTheory_Rg_BcB_F_RS_JB_joinMod_holds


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
theorem _root_.solution : JoinMod := JB.joinMod_holds
end PositivityTheory.Rg.BcB.F.RS
