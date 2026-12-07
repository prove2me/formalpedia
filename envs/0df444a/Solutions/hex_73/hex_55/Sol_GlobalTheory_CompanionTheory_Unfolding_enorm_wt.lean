-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Unfolding.enorm_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:18.383414+00:00
-- url     : https://prove2.me/submissions/f32926a2-388b-431c-8262-b06ec88da23e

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
theorem _root_.solution {β : ℍ → ℝ} (hβ : IsWt L β) (w : ℍ) (x : ℂ) :
    ‖(β w : ℂ) * x‖ₑ = ENNReal.ofReal (β w) * ‖x‖ₑ := by
  rw [enorm_mul, ← ofReal_norm_eq_enorm (β w : ℂ), Complex.norm_real, Real.norm_of_nonneg (hβ.2.1 w).1]
end GlobalTheory.CompanionTheory.Unfolding
