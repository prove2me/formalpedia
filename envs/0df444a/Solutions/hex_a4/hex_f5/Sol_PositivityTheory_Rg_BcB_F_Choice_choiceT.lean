-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Choice.choiceT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:38:00.146699+00:00
-- url     : https://prove2.me/submissions/ab29001c-5030-4637-bb94-2a4055581b23

import Definitions.hex_f8.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ChoiceTOf
import Definitions.hex_36.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_UnitPowerEqResiduePower
import Definitions.hex_8a.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_EvalGLShift
import Definitions.hex_19.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ChoiceT
import Theorems.hex_5c.hex_ba.Thm_PositivityTheory_Rg_BcB_F_Choice_chiEval
import Theorems.hex_97.hex_d9.Thm_PositivityTheory_Rg_BcB_F_Choice_choiceTOf
import Theorems.hex_91.hex_f2.Thm_PositivityTheory_Rg_BcB_F_Choice_gapRes
import Theorems.hex_bb.hex_65.Thm_PositivityTheory_Rg_BcB_F_F5_peakCone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Choice
namespace PositivityTheory.Rg.BcB.F.Choice
theorem _root_.solution : ChoiceT := choiceTOf PositivityTheory.Rg.BcB.F.F5.peakCone chiEval gapRes
end PositivityTheory.Rg.BcB.F.Choice
