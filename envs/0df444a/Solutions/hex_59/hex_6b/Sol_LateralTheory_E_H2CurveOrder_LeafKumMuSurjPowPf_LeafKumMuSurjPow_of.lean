-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf.LeafKumMuSurjPow_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:03:33.325136+00:00
-- url     : https://prove2.me/submissions/c396513a-9948-4143-88eb-c9f2ca7c086b

import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Definitions.hex_83.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPowPf
import Theorems.hex_92.hex_e1.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPowPf_pow_pf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf
theorem _root_.solution : LeafKumMuSurjPow := pow_pf
end LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf
