-- Prove2me | solution 1 for GlobalTheory.Cong.OpPoly.opHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:56:49.910487+00:00
-- url     : https://prove2.me/submissions/e357b0a6-fe00-400e-9ad1-edd054b33d52

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_9c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OpOfAevalExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
noncomputable section
open GlobalTheory GlobalTheory.Cong GlobalTheory.Cong.OpPoly
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
namespace GlobalTheory.Cong.OpPoly
theorem _root_.solution (v : V) (F : G →₀ ℂ) : opHom ρ v F = opOf ρ F v := by
  rw [opHom, Finsupp.liftAddHom_apply, opOf]
  exact Finsupp.sum_congr fun g _ => rfl
end GlobalTheory.Cong.OpPoly
