-- Prove2me | solution 1 for GlobalTheory.Cong.OpPoly.opOf_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:57:28.683384+00:00
-- url     : https://prove2.me/submissions/7f8f8912-ec82-4531-a3d1-2096772b0756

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
theorem _root_.solution (g : G) (c : ℂ) (v : V) : opOf ρ (Finsupp.single g c) v = c • ρ g v := by
  simp [opOf, Finsupp.sum_single_index]
end GlobalTheory.Cong.OpPoly
