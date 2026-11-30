-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.dd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:03:34.147068+00:00
-- url     : https://prove2.me/submissions/4d885ae2-3791-45cd-bc85-e55a1c4a9609

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution (u : V) {F G : V → ℂ} (hF : ContDiff ℂ ∞ F) (hG : ContDiff ℂ ∞ G) :
    dd u (fun z => F z * G z) = fun z => dd u F z * G z + F z * dd u G z := by
  funext x
  simp only [dd]
  rw [show (fun z => F z * G z) = F * G from rfl, fderiv_mul (hF.differentiable (by simp) x) (hG.differentiable (by simp) x)]
  simp; ring
end GlobalTheory.MomN.MahlerProd
