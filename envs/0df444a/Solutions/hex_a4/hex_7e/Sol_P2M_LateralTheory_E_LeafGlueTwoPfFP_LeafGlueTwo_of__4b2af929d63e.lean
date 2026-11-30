-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafGlueTwoPfFP_LeafGlueTwo_of__4b2af929d63e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:14:15.791665+00:00
-- url     : https://prove2.me/submissions/8d0d701f-f731-44b5-ba83-01a8e69d6b2e

import Definitions.hex_c7.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPf
import Definitions.hex_2c.hex_e4.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPfFP
import Theorems.hex_81.hex_8d.Thm_LateralTheory_E_LeafGlueTwoPfFP_pushout_finitePresentation_of_quasiSeparated
import Theorems.hex_47.hex_77.Thm_LateralTheory_E_LeafGlueTwoPf_LeafGlueTwo_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafGlueTwoPf GlobalTheory.GlueModels
namespace LateralTheory.E.LeafGlueTwoPfFP
theorem _root_.solution (hQ : LateralTheory.E.LeafGlueTwoPfFP.LeafPushoutQS) :
    LateralTheory.E.LeafObjGluePf.LeafGlueTwo :=
  LateralTheory.E.LeafGlueTwoPf.LeafGlueTwo_of (LateralTheory.E.LeafGlueTwoPfFP.pushout_finitePresentation_of_quasiSeparated hQ)
end LateralTheory.E.LeafGlueTwoPfFP
