-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordExtend.gm_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:51.086814+00:00
-- url     : https://prove2.me/submissions/6dac0d46-e170-4f70-9daf-b13217bb877b

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.CoordExtend
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.CoordExtend
theorem _root_.solution (ξ : Spec (CommRingCat.of Ω) ⟶ X) {p q : X} (hp : genPt ξ ⤳ p) (hq : genPt ξ ⤳ q)
    (w : p ⤳ q) (t : X.presheaf.stalk q) :
    gm ξ hp ((X.presheaf.stalkSpecializes w).hom t) = gm ξ hq t := by
  change (X.presheaf.stalkSpecializes w ≫ X.presheaf.stalkSpecializes hp ≫ gpC ξ).hom t =
    (X.presheaf.stalkSpecializes hq ≫ gpC ξ).hom t
  rw [← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp]
end GlobalTheory.CompanionTheory.Ar.CoordExtend
