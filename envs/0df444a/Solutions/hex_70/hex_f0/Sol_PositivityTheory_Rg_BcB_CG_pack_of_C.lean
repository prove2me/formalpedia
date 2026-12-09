-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.pack_of_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:39:45.477506+00:00
-- url     : https://prove2.me/submissions/2ac91778-efbf-415a-9a86-d4d296d9fa75

import Definitions.hex_c5.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_SmoothOfHolds
import Definitions.hex_85.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_GelOf
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_OnlyIsotropic
import Definitions.hex_2d.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PackOfC
import Theorems.hex_f3.hex_f1.Thm_PositivityTheory_Rg_BcB_CG_gelOf_of
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_CompanionTheory_Size_sizeBasic
import Theorems.hex_b4.hex_17.Thm_PositivityTheory_Rg_BcB_CG_pack_of_gel
import Theorems.hex_d4.hex_d7.Thm_PositivityTheory_Rg_BcB_D1_sizeBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution (hW : WaveEx) (hB : Bridge.BridgeSt) : Pack :=
  pack_of_gel PositivityTheory.Rg.BcB.D1.sizeBasic hB (gelOf_of hW)
end PositivityTheory.Rg.BcB.CG
