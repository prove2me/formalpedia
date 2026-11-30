-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.LeafKumMuMap_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:41:33.834652+00:00
-- url     : https://prove2.me/submissions/6986fb09-654c-41b8-ba04-2fd8c72c2094

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf
import Theorems.hex_f3.hex_74.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuMapPf_kappa_pow
import Theorems.hex_b1.hex_eb.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuMapPf_gen_kappa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuMapPf
variable (q : ℕ) [NeZero q]
namespace LateralTheory.E.H2CurveOrder.LeafKumMuMapPf
theorem _root_.solution : LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf.LeafKumMuMap := by
  intro q _ B _ _
  exact ⟨kappa q, kappa_pow q, gen_kappa q⟩
end LateralTheory.E.H2CurveOrder.LeafKumMuMapPf
