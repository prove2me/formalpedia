-- Prove2me | solution 1 for GlobalTheory.WeierstrassCurve.isGrpPullback_mapHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:21:17.980153+00:00
-- url     : https://prove2.me/submissions/d1231e5a-fa20-46e5-a033-89a6fa7424ac

import Mathlib
import Definitions.hex_70.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IrrelevantLeMapLinearGradedMap
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsLiftAddOfIsReducedEq
import Theorems.hex_89.hex_c6.Thm_GlobalTheory_WeierstrassCurve_mul_left_mapHom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
open GlobalTheory
open GlobalTheory.WeierstrassCurve
open AddLaw
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
variable [W.IsElliptic]
namespace GlobalTheory.WeierstrassCurve
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (W : WeierstrassCurve R)
    [W.IsElliptic] {W' : WeierstrassCurve R'} [W'.IsElliptic] (f : R →+* R') (h : W.map f = W') :
    ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsGrpPullback (schemeOver W') (schemeOver W)
      (Spec.map (CommRingCat.ofHom f)) (mapHom W f h) :=
  ⟨isPullback_mapHom W f h, fun T _ _ x₀ y₀ hx hy =>
    ((mul_left_mapHom W f h (𝟙 T.left) (x := x₀) (y := y₀) (hx.symm.trans (Category.id_comp _).symm)
      (hy.symm.trans (Category.id_comp _).symm)).trans (Category.id_comp _)).symm⟩
end GlobalTheory.WeierstrassCurve
