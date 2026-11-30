-- Prove2me | solution 1 for LateralTheory.E.SpreadingOutSmoothness.leafAlgDescend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:17:34.61441+00:00
-- url     : https://prove2.me/submissions/9ee649a8-2b1d-4824-8c8a-01fe68c11406

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_18.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothAffSmPf
import Mathlib
import Definitions.hex_c4.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmooth1Of
import Theorems.hex_7d.hex_fd.Thm_LateralTheory_E_SpreadingOutSmoothness_algDescend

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
theorem _root_.solution : LeafAlgDescend := fun k _ Ω _ _ R A _ _ hfp hs P => algDescend k Ω R A hfp hs P
end LateralTheory.E.SpreadingOutSmoothness
