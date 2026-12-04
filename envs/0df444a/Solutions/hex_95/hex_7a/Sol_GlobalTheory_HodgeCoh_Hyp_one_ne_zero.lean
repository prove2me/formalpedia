-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.Hyp.one_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:14:29.900219+00:00
-- url     : https://prove2.me/submissions/96eba65d-37be-4d0f-9396-e9872b4babc6

import Mathlib
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_8e.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_InstFintypeHodgeBidegree
import Theorems.hex_b8.hex_34.Thm_GlobalTheory_CechDR_cechDeRhamTotalCocyclesTwo_one
import Theorems.hex_12.hex_ec.Thm_GlobalTheory_HodgeCoh_HypF_mk_eq_zero
import Theorems.hex_8e.hex_73.Thm_GlobalTheory_HodgeCoh_Hyp_mk_eq_zero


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
open CategoryTheory AlgebraicGeometry KaehlerDifferential
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR GlobalTheory.CatH
universe v u v' u'
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
namespace GlobalTheory.HodgeCoh
namespace Hyp
theorem _root_.solution (T : C) [Nontrivial (F.obj T)] : Hyp.one F ≠ 0 := fun h ↦ by
  have h1 : Tot.one F = 0 := Hyp.mk_eq_zero.1 h
  have h2 := (Tot.sg_same rfl (oneTerm F)).symm.trans (congrFun h1 ⟨(0, 0), rfl⟩)
  exact _root_.one_ne_zero (α := DR R (F.obj T))
    (congrArg Subtype.val (congrFun h2 (ComposableArrows.mk₀ T)))
end Hyp
end GlobalTheory.HodgeCoh
