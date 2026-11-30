-- Prove2me | solution 1 for GlobalTheory.AbDual.mul_left_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:31:31.423291+00:00
-- url     : https://prove2.me/submissions/f597eb8a-a519-43dc-bba0-baf4fd07ff0d

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution (hφ : IsGrpPullback G' G b φ) {X : Scheme.{0}} {s : X ⟶ S'} {s₀ : X ⟶ S}
    (hs : s ≫ b = s₀) {x y : Over.mk s ⟶ G'} {x₀ y₀ : Over.mk s₀ ⟶ G} (hx : x.left ≫ φ = x₀.left)
    (hy : y.left ≫ φ = y₀.left) : (x * y).left ≫ φ = (x₀ * y₀).left := by
  subst hs
  exact (hφ.2 _ x y x₀ y₀ hx.symm hy.symm).symm
end GlobalTheory.AbDual
