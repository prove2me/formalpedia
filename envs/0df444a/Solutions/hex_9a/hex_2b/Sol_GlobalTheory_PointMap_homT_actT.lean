-- Prove2me | solution 1 for GlobalTheory.PointMap.homT_actT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T06:08:41.067685+00:00
-- url     : https://prove2.me/submissions/21fc0655-cc13-4cce-bbeb-6170ef25c095

import Mathlib
import Definitions.hex_8e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairTAdjTLeft
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Definitions.hex_1c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallDual
import Definitions.hex_85.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodPointDimOne
import Theorems.hex_c1.hex_9f.Thm_GlobalTheory_PointMap_mapT_actT
import Theorems.hex_bb.hex_33.Thm_GlobalTheory_PointMap_homC_act
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.TorusTateLie
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PointMap
variable {Λ : Type} [CommRing Λ] [StarRing Λ] {p : ℕ} [Fact p.Prime] {C : Type} [Field C]
  {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C] (hv : v.Integers O) (ε : Eps p C) {R : Type}
  [CommRing R] (j : R →+* O) {B B' B'' : Out.PolAV (Sp R)} (o : B.OAct Λ) (o' : B'.OAct Λ) (o'' : B''.OAct Λ)
variable {f : B.A ⟶ B'.A} [IsMonHom f]
namespace GlobalTheory.PointMap
theorem _root_.solution (h : ∀ a, o.act a ≫ f = f ≫ o'.act a) (a : Λ) (t : (goodPoint hv ε j B o).T) :
    homT hv ε j o o' f ((goodPoint hv ε j B o).actT a t) = (goodPoint hv ε j B' o').actT a (homT hv ε j o o' f t) :=
  mapT_actT (P := goodPoint hv ε j B o) (P' := goodPoint hv ε j B' o') _ (homC_act hv ε j o o' h) a t
end GlobalTheory.PointMap
