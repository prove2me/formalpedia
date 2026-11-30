-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordExtend.gm_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:50:02.686482+00:00
-- url     : https://prove2.me/submissions/a98f0129-2c9e-4a47-9953-947c305d0b06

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
theorem _root_.solution (ξ : Spec (CommRingCat.of Ω) ⟶ X) {U : X.Opens} {p q : X} (hp : genPt ξ ⤳ p)
    (hq : genPt ξ ⤳ q) (hpU : p ∈ U) (hqU : q ∈ U) (g : Γ(X, U)) :
    gm ξ hp ((X.presheaf.germ U p hpU).hom g) = gm ξ hq ((X.presheaf.germ U q hqU).hom g) := by
  have hg : genPt ξ ∈ U := hp.mem_open U.2 hpU
  have e : ∀ (r : X) (hr : genPt ξ ⤳ r) (hrU : r ∈ U), gm ξ hr ((X.presheaf.germ U r hrU).hom g) =
      (X.presheaf.germ U (genPt ξ) hg ≫ gpC ξ).hom g := by
    intro r hr hrU
    change (X.presheaf.germ U r hrU ≫ X.presheaf.stalkSpecializes hr ≫ gpC ξ).hom g = _
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
  rw [e p hp hpU, e q hq hqU]
end GlobalTheory.CompanionTheory.Ar.CoordExtend
