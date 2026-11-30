-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuSurjPrimPf.LeafKumMuSurjPrim_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:04:16.816512+00:00
-- url     : https://prove2.me/submissions/cd00ad90-4929-45e4-a9a2-a28e9e5334d6

import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Definitions.hex_57.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPrimPf
import Theorems.hex_f5.hex_dc.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPrimPf_LeafKumMuSurjPrim_pf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPrimPf
namespace LateralTheory.E.H2CurveOrder.LeafKumMuSurjPrimPf
theorem _root_.solution : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.LeafKumMuSurjPrim := LeafKumMuSurjPrim_pf
end LateralTheory.E.H2CurveOrder.LeafKumMuSurjPrimPf
