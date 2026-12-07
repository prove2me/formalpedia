-- Prove2me | solution 1 for GlobalTheory.T.limit_lists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:40.776217+00:00
-- url     : https://prove2.me/submissions/2ae14c19-a13c-4149-8d47-f1f7a65c53fc

import Mathlib
import Definitions.hex_e1.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitLists
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_ae.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitListsStatement
import Theorems.hex_0e.hex_3d.Thm_GlobalTheory_CompanionTheory_EGlue_limLists
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.EGlue
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.EGlue.ConvStrip → GlobalTheory.CompanionTheory.EGlue.ConvShift → GlobalTheory.CompanionTheory.EGlue.ConvComp → GlobalTheory.CompanionTheory.EGlue.LimLists := by
  first | exact @GlobalTheory.CompanionTheory.EGlue.limLists | exact GlobalTheory.CompanionTheory.EGlue.limLists | (intros; apply GlobalTheory.CompanionTheory.EGlue.limLists <;> assumption)
end _root_.GlobalTheory.T
