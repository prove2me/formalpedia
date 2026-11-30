-- Prove2me | solution 1 for P2M_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_LeafKumMuSurj_of___f01070da0bf8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:39:37.557484+00:00
-- url     : https://prove2.me/submissions/a701af93-ff1b-4c55-86b6-4884c186e880

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Theorems.hex_cf.hex_ee.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_LeafKumMuSurjLoc_of
import Theorems.hex_93.hex_8c.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_LeafKumMuSurj_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
theorem _root_.solution (hU' : LeafKumMuSurjUnit) (hR : LeafKumMuSurjRoot) (hI : LeafKumMuSurjInj) : LeafKumMuSurj :=
  LeafKumMuSurj_of (LeafKumMuSurjLoc_of hU' hR) hI
end LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
