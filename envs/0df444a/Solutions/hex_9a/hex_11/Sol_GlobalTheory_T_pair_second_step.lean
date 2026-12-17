-- Prove2me | solution 1 for GlobalTheory.T.pair_second_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:33:18.255835+00:00
-- url     : https://prove2.me/submissions/425a5b33-b67b-4e2c-ae1b-449e1f1eedd4

import Mathlib
import Definitions.hex_23.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairSecondStep
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_40.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairSecondStepStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_62.hex_ea.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_pairStep__bc4048dfc6b1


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
theorem _root_.solution : GlobalTheory.CompanionTheory.EGlue.PairSlices → GlobalTheory.CompanionTheory.EGlue.PairStep₂ := by
  first | exact @GlobalTheory.CompanionTheory.EGlue.pairStep₂ | exact GlobalTheory.CompanionTheory.EGlue.pairStep₂ | (intros; apply GlobalTheory.CompanionTheory.EGlue.pairStep₂ <;> assumption)
end _root_.GlobalTheory.T
