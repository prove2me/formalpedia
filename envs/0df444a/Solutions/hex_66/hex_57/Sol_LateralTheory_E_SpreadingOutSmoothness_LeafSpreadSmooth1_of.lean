-- Prove2me | solution 1 for LateralTheory.E.SpreadingOutSmoothness.LeafSpreadSmooth1_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:20:21.336757+00:00
-- url     : https://prove2.me/submissions/ff7ff896-2b0e-44f1-98bc-9abfa82329f7

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_18.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothAffSmPf
import Mathlib
import Definitions.hex_c4.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmooth1Of
import Theorems.hex_8f.hex_03.Thm_LateralTheory_E_SpreadingOutSmoothness_leafAlgDescend
import Theorems.hex_f8.hex_91.Thm_LateralTheory_E_LeafSpreadSmoothAffSmPf_LeafSpreadSmoothAffSm_of
import Theorems.hex_e5.hex_10.Thm_LateralTheory_E_LeafSpreadSmoothPf_LeafSpreadSmooth_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.SpreadingOutSmoothness
namespace LateralTheory.E.SpreadingOutSmoothness
theorem _root_.solution (hB : LateralTheory.E.LeafSpreadSmoothPf.LeafSpreadRelDim) (hT : LeafStalkOfAlg) :
    LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadSmooth1 :=
  LateralTheory.E.LeafSpreadSmoothPf.LeafSpreadSmooth_of
    (LateralTheory.E.LeafSpreadSmoothAffSmPf.LeafSpreadSmoothAffSm_of (hT leafAlgDescend)) hB
end LateralTheory.E.SpreadingOutSmoothness
