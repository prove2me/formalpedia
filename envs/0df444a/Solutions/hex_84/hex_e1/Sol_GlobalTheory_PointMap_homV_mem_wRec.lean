-- Prove2me | solution 1 for GlobalTheory.PointMap.homV_mem_wRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:47:41.896805+00:00
-- url     : https://prove2.me/submissions/47c01375-6609-40c4-8f9b-65106fd4e4de

import Mathlib
import Definitions.hex_8e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairTAdjTLeft
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Definitions.hex_1c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallDual
import Definitions.hex_85.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodPointDimOne
import Theorems.hex_fc.hex_0e.Thm_GlobalTheory_PointMap_mapV_mem_wRec
import Theorems.hex_8a.hex_b5.Thm_GlobalTheory_PointMap_homO_act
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
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
variable [IsAlgClosed C] [CharZero C] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C]
variable {f : B.A ⟶ B'.A} [IsMonHom f]
namespace GlobalTheory.PointMap
theorem _root_.solution (h : ∀ a, o.act a ≫ f = f ≫ o'.act a) (τ : Λ →+* O) {x : (goodPoint hv ε j B o).V}
    (hx : x ∈ (goodPoint hv ε j B o).wRec τ) : homV hv ε j o o' f x ∈ (goodPoint hv ε j B' o').wRec τ :=
  mapV_mem_wRec (P := goodPoint hv ε j B o) (P' := goodPoint hv ε j B' o') _ (homO hv ε j o o' f) rfl (toA_homO hv ε j o o' f)
    (homO_act hv ε j o o' h) τ hx
end GlobalTheory.PointMap
