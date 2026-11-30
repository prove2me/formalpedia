-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.ExactPf.hpb_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:02.282795+00:00
-- url     : https://prove2.me/submissions/0259d21d-88a4-4157-952a-4b492c9d152a

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.ExactPf
variable {R : Type} [CommRing R] {A B D I : Cx R}
namespace LateralTheory.CohomologicalPurity.Bd.ExactPf
theorem _root_.solution (f : A ⟶ B) {n : ℤ} (b : Cocycle B I n) :
    hpb f I n (CohomologyClass.mk b) = CohomologyClass.mk (zpb f b) := rfl
end LateralTheory.CohomologicalPurity.Bd.ExactPf
