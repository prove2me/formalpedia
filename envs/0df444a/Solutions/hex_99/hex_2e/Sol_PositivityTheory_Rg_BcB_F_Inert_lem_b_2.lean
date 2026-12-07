-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.F.Inert.lem_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:15:42.277641+00:00
-- url     : https://prove2.me/submissions/15bcfb73-4838-4c61-9312-f7828db76da8

import Definitions.hex_c8.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_UnifOfP
import Definitions.hex_fe.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_SatUniqA
import Definitions.hex_fb.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LemA
import Theorems.hex_d2.hex_56.Thm_PositivityTheory_Rg_BcB_F_Inert_satUniq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Inert
namespace PositivityTheory.Rg.BcB.F.Inert
theorem _root_.solution : SatUniq := satUniq
end PositivityTheory.Rg.BcB.F.Inert
