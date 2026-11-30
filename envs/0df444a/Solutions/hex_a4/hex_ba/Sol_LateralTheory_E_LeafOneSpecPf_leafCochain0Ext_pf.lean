-- Prove2me | solution 1 for LateralTheory.E.LeafOneSpecPf.leafCochain0Ext_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:46:15.599701+00:00
-- url     : https://prove2.me/submissions/cdaa2464-2823-459d-a3bb-5d20ed3ea299

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_e5.hex_0c.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationNaturalInRestriction
import Definitions.hex_16.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneSpecPf
import Theorems.hex_f0.hex_f8.Thm_LateralTheory_E_LeafOneSpecPf_cochain0_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafOneSpecPf
open LateralTheory.E.CupProductRingLaws
namespace LateralTheory.E.LeafOneSpecPf
theorem _root_.solution : LeafCochain0Ext := fun R _ F E α β h => cochain0_ext R F E α β h
end LateralTheory.E.LeafOneSpecPf
