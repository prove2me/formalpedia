-- Prove2me | solution 1 for LateralTheory.E.LeafPrimCoverPf.LeafPrimCover_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:49:20.293134+00:00
-- url     : https://prove2.me/submissions/05a3b7f0-e0cc-407f-8c1f-dd8f2b6a46a7

import Definitions.hex_16.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneSpecPf
import Definitions.hex_c0.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafPrimCoverPf
import Theorems.hex_04.hex_dc.Thm_LateralTheory_E_LeafPrimCoverPf_leafPrimCover_pf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafPrimCoverPf
namespace LateralTheory.E.LeafPrimCoverPf
theorem _root_.solution : LateralTheory.E.LeafOneSpecPf.LeafPrimCover := leafPrimCover_pf
end LateralTheory.E.LeafPrimCoverPf
