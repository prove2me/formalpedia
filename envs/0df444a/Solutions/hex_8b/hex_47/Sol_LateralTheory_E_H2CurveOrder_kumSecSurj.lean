-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.kumSecSurj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:01:40.944847+00:00
-- url     : https://prove2.me/submissions/33e5d40f-0774-4e7c-872f-b3b7badf856f

import Definitions.hex_0d.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumDeltaPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf
import Definitions.hex_da.hex_a7.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPfGlue
import Definitions.hex_2e.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPf
import Definitions.hex_66.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_GmSepPf
import Definitions.hex_83.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPowPf
import Definitions.hex_57.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPrimPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf
import Definitions.hex_b3.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_ResMapNsmulHomotopy
import Theorems.hex_37.hex_0a.Thm_LateralTheory_E_H2CurveOrder_LeafKumSecSurjPf_LeafKumSecSurj_of
import Theorems.hex_5f.hex_d0.Thm_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_LeafUnitRoot_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder
open LateralTheory.E.E4 LeafKumSeqPf KummerH0Surjection
namespace LateralTheory.E.H2CurveOrder
theorem _root_.solution : LeafKumSecSurj := LeafKumSecSurjPf.LeafKumSecSurj_of LeafUnitRootPf.LeafUnitRoot_of
end LateralTheory.E.H2CurveOrder
