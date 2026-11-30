-- Prove2me | solution 1 for LateralTheory.E.LeafUnitPairPf.LeafUnitPair_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:56:15.53102+00:00
-- url     : https://prove2.me/submissions/67925741-4b4b-4044-9008-8610e0d53889

import Definitions.hex_08.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRingUnitPf
import Definitions.hex_0b.hex_bd.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitPairPf
import Theorems.hex_0a.hex_45.Thm_LateralTheory_E_LeafUnitPairPf_unitPairLoc_of
import Theorems.hex_0a.hex_30.Thm_LateralTheory_E_LeafUnitPairPf_leafUnitPair_of_loc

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitPairPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafRingUnitPf
namespace LateralTheory.E.LeafUnitPairPf
theorem _root_.solution (h : LeafUnitPairG) : LeafUnitPair := leafUnitPair_of_loc (unitPairLoc_of h)
end LateralTheory.E.LeafUnitPairPf
