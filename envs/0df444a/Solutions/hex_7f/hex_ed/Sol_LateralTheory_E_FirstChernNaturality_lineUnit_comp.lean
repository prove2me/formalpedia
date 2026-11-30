-- Prove2me | solution 1 for LateralTheory.E.FirstChernNaturality.lineUnit_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:35.263837+00:00
-- url     : https://prove2.me/submissions/6f47f40c-c7c2-4aef-aaaa-afe2622dd3d1

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_7e.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_FirstChernNaturality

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
open LateralTheory LateralTheory.E LateralTheory.E.FirstChernNaturality
variable {R : Type} [CommRing R]
namespace LateralTheory.E.FirstChernNaturality
theorem _root_.solution {E E' : Spc} (f : E ⟶ E') (L : E' ⟶ ofCat (glCat 1)) {U : Scheme.{0}} (x : Sx E 1 U) :
    lineUnit (f ≫ L) x = lineUnit L ((f.app (op (SimplexCategory.mk 1))).app (op U) x) := rfl
end LateralTheory.E.FirstChernNaturality
