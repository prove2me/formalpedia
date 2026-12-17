-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.RS.reading_split_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:12:13.613486+00:00
-- url     : https://prove2.me/submissions/b9dca822-aff1-4898-99d8-3c55b878923a

import Definitions.hex_0f.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_ReadSplitOfJoin
import Definitions.hex_97.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_OfEqOfLocComp
import Definitions.hex_05.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_ReadingModuleHolds
import Theorems.hex_57.hex_8c.Thm_PositivityTheory_Rg_BcB_F_RS_join_module_holds
import Theorems.hex_71.hex_81.Thm_PositivityTheory_Rg_BcB_F_RS_readSplit_of_join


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
theorem _root_.solution : ReadSplit := readSplit_of_join join_module_holds
end PositivityTheory.Rg.BcB.F.RS
