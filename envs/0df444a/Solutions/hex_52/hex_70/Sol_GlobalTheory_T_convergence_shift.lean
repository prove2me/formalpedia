-- Prove2me | solution 1 for GlobalTheory.T.convergence_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:53:46.894923+00:00
-- url     : https://prove2.me/submissions/5a3a8d94-52f4-4cb8-8e83-e14dee8b53f4

import Mathlib
import Definitions.hex_59.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceShift
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_27.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceShiftStatement
import Theorems.hex_2c.hex_a3.Thm_GlobalTheory_CompanionTheory_EGlue_convShift_holds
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
theorem _root_.solution : GlobalTheory.CompanionTheory.EGlue.ConvShift := by
  first | exact @GlobalTheory.CompanionTheory.EGlue.convShift_holds | exact GlobalTheory.CompanionTheory.EGlue.convShift_holds | (intros; apply GlobalTheory.CompanionTheory.EGlue.convShift_holds <;> assumption)
end _root_.GlobalTheory.T
