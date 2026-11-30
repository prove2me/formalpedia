-- Prove2me | solution 1 for GlobalTheory.ArcPull.mul_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:41:34.199032+00:00
-- url     : https://prove2.me/submissions/4b3dde5c-0901-4548-a36d-d504cbaf1767

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {S S' : Scheme.{0}} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] [IsCommMonObj A] [IsCommMonObj A']
  {f : S' ⟶ S} {Φ : A'.left ⟶ A.left} {L : LB A.left} {L' : LB A'.left}
omit [IsCommMonObj A] [IsCommMonObj A']
namespace GlobalTheory.ArcPull
theorem _root_.solution (gp : IsGrpPullback A' A f Φ) {T' : Over S'} {T : Over S} (h : T'.left ⟶ T.left) {x' y' : T' ⟶ A'}
    {x y : T ⟶ A} (hx : x'.left ≫ Φ = h ≫ x.left) (hy : y'.left ≫ Φ = h ≫ y.left) :
    (x' * y').left ≫ Φ = h ≫ (x * y).left := by
  have hh : h ≫ T.hom = T'.hom ≫ f := by
    rw [← Over.w x, ← Category.assoc, ← hx, Category.assoc, gp.1.w, ← Category.assoc, Over.w]
  let ρ : Over.mk (T'.hom ≫ f) ⟶ T := Over.homMk h hh
  have e := gp.2 T' x' y' (ρ ≫ x) (ρ ≫ y) hx.symm hy.symm
  rw [← MonObj.comp_mul] at e
  exact e.symm
end GlobalTheory.ArcPull
