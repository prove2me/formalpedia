-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.contDiff_dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:30.106919+00:00
-- url     : https://prove2.me/submissions/c688a7ef-c9c5-4274-b7c9-74c06754812d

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
theorem _root_.solution (u : V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f) : ContDiff ℂ ∞ (dd u f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const
end GlobalTheory.MomN.MahlerProd
