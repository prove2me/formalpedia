-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Unfolding.mp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:58.749503+00:00
-- url     : https://prove2.me/submissions/16222a1d-c55e-4d52-9755-6bce2b278ad2

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_08.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentsTransferOneOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory CongruenceSubgroup Filter Topology ModularGroup
open scoped MatrixGroups ModularForm Modular ENNReal
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unfolding
variable {L : ℕ}
namespace GlobalTheory.CompanionTheory.Unfolding
theorem _root_.solution (g : SL(2, ℤ)) : MeasurePreserving (fun z : ℍ => g • z) volume volume := by
  exact measurePreserving_smul (g : GL (Fin 2) ℝ) volume
end GlobalTheory.CompanionTheory.Unfolding
