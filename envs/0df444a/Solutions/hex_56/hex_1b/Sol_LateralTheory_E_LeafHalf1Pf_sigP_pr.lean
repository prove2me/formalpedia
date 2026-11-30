-- Prove2me | solution 1 for LateralTheory.E.LeafHalf1Pf.sigP_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:17.884613+00:00
-- url     : https://prove2.me/submissions/769618f5-433d-4555-b3b8-746c9ffc49b8

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
import Theorems.hex_02.hex_a6.Thm_LateralTheory_E_LeafHalf1Pf_ofCatMap_comp
import Theorems.hex_ad.hex_9f.Thm_LateralTheory_E_LeafHalf1Pf_e_sig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf
namespace LateralTheory.E.LeafHalf1Pf
theorem _root_.solution (a b : ℕ) : sigP a b ≫ PGL.pr (a + b) = ofCatMap (pr1 a b) ≫ ofCatMap (blockNat a b) :=
  (ofCatMap_comp _ _).symm.trans ((congrArg ofCatMap (e_sig a b)).trans (ofCatMap_comp _ _))
end LateralTheory.E.LeafHalf1Pf
