-- Prove2me | solution 1 for GlobalTheory.T.pair_first_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:33:50.861579+00:00
-- url     : https://prove2.me/submissions/9e492374-0f62-4305-9d70-fa2ecd9dfb0d

import Mathlib
import Definitions.hex_4d.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairFirstStep
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_ae.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairFirstStepStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_60.hex_3e.Thm_P2M_GlobalTheory_CompanionTheory_EGlue_TensorOne_pairStep__of_slices_3ee4f53ed6cb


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
theorem _root_.solution : GlobalTheory.CompanionTheory.EGlue.PairSlices → GlobalTheory.CompanionTheory.EGlue.PairStep₁ := by
  first | exact @GlobalTheory.CompanionTheory.EGlue.TensorOne.pairStep₁_of_slices | exact GlobalTheory.CompanionTheory.EGlue.TensorOne.pairStep₁_of_slices | (intros; apply GlobalTheory.CompanionTheory.EGlue.TensorOne.pairStep₁_of_slices <;> assumption)
end _root_.GlobalTheory.T
