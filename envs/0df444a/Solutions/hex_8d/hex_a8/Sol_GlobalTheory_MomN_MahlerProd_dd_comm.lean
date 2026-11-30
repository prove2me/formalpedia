-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.dd_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:03:32.203368+00:00
-- url     : https://prove2.me/submissions/ac1d4d7a-5522-494b-99a6-fecdd2ef8296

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
theorem _root_.solution (u w : V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f) : dd u (dd w f) = dd w (dd u f) := by
  funext x
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))
  have hd : DifferentiableAt ℂ (fderiv ℂ f) x :=
    (contDiff_infty_iff_fderiv.1 hf).2.differentiable (by simp) x
  show fderiv ℂ (fun y => fderiv ℂ f y w) x u = fderiv ℂ (fun y => fderiv ℂ f y u) x w
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simp [hs u w]
end GlobalTheory.MomN.MahlerProd
