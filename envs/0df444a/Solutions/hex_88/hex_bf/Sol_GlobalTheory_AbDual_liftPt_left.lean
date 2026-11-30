-- Prove2me | solution 1 for GlobalTheory.AbDual.liftPt_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:41:20.663844+00:00
-- url     : https://prove2.me/submissions/d9fde88c-2d8a-4c21-ae1c-5efa13ce0791

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S S' : Scheme.{0}} {b : S' ⟶ S}
variable {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G'] {φ : G'.left ⟶ G.left}
namespace GlobalTheory.AbDual
theorem _root_.solution (hφ : IsGrpPullback G' G b φ) {X : Scheme.{0}} (s : X ⟶ S') (x : X ⟶ G.left)
    (w : x ≫ G.hom = s ≫ b) : (liftPt hφ s x w).left ≫ φ = x :=
  hφ.1.lift_fst _ _ _
end GlobalTheory.AbDual
