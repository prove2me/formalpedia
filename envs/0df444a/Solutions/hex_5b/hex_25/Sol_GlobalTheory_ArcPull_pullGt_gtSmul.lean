-- Prove2me | solution 1 for GlobalTheory.ArcPull.pullGt_gtSmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:20:01.197017+00:00
-- url     : https://prove2.me/submissions/5e80ab10-4b90-4404-8437-15c7a7111bef

import Mathlib
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Theorems.hex_30.hex_85.Thm_GlobalTheory_ArcPull_isPullGtF_iff_eq
import Theorems.hex_df.hex_6e.Thm_GlobalTheory_ArcPull_cPoint_proj
import Theorems.hex_9b.hex_7f.Thm_GlobalTheory_ArcPull_ros_val
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable (hG : GlobalFnsSt) (hF : Compat φ F)
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] [Module O D'.X] {oa : D.OAct O} {oa' : D'.OAct O}
  (hx : ∀ (a : O) y, hD.xe (a • y) = a • hD.xe y)
  (ho : ∀ a, (oa'.onB.act a).left ≫ proj hD = proj hD ≫ (oa.onB.act a).left)
include hx ho
namespace GlobalTheory.ArcPull
theorem _root_.solution (a : O) (g : GtPtF D F) :
    pullGt hD hG hF (gtSmul hG oa a g) = gtSmul hG oa' a (pullGt hD hG hF g) := by
  have h := isPullGtF_pullGt hD hG hF g
  set g' := pullGt hD hG hF g
  have := oa'.onB.hom a
  have := oa'.onB.hom (star a)
  refine ((isPullGtF_iff_eq hD hG hF _ _).1 (isPullGtF_of_val hD hF ?_ fun χ y J J' hJ hJ' => ?_)).symm
  · rw [gtSmul_b, gtSmul_b, Over.comp_left, Over.comp_left, Category.assoc, ho, ← Category.assoc]
    exact congrArg (· ≫ _) h.1
  · let Ω : (TF (R := R') F ⟶ D'.P.A) → ((Sp F).presheaf.stalk y)ˣ := fun x => om hD.w y J J' x.left
    let V : ((Sp F).presheaf.stalk y)ˣ := val₂ (rosGen hG oa a) (T := TF (R := R) F) y J (cP D _ (hD.xe χ)) g.b
    let V' : ((Sp F).presheaf.stalk y)ˣ := val₂ (rosGen hG oa' a) (T := TF (R := R') F) y J' (cP D' _ χ) g'.b
    have e₁ : vS ((gtSmul hG oa a g).s (hD.xe χ)) y J = vS (g.s (star a • hD.xe χ)) y J * V :=
      gtSmul_val hG oa a g (hD.xe χ) hJ
    have e₂ : vS ((gtSmul hG oa' a g').s χ) y J' = vS (g'.s (star a • χ)) y J' * V' := gtSmul_val hG oa' a g' χ hJ'
    have e₃ := pullGt_val hD h (star a • χ) (𝟙 _) hJ hJ'
    have e₄ : V = Ω ((cP D' _ χ ≫ oa'.onB.act (star a)) * g'.b) * (Ω (cP D' _ χ ≫ oa'.onB.act (star a)))⁻¹ *
        (Ω g'.b)⁻¹ * (Ω (cP D' _ χ * (g'.b ≫ oa'.onB.act a)))⁻¹ * Ω (cP D' _ χ) * Ω (g'.b ≫ oa'.onB.act a) * V' :=
      ros_val hG (pull_grp hD) D'.P.isAb D.P.isLB D'.P.isLB hD.w_gen (ho (star a)) (ho a)
      (rosGen_isRos hG oa a) (rosGen_isRos hG oa' a) (cP D' (TF (R := R') F) χ) g'.b
      (lift (cP D (TF (R := R) F) (hD.xe χ)) g.b).left
      (((cPoint_proj hD (T := TF (R := R) F) (T' := TF (R := R') F) (𝟙 _) (hF.base.trans (Category.id_comp _).symm) χ).trans
        (Category.id_comp _)).trans (congrArg (fun q => q.left) (lift_fst (cP D (TF (R := R) F) (hD.xe χ)) g.b).symm))
      (h.1.trans (congrArg (fun q => q.left) (lift_snd (cP D (TF (R := R) F) (hD.xe χ)) g.b).symm)) hJ hJ'
    simp only [Category.id_comp] at e₃
    have e₅ : vS (g.s (hD.xe (star a • χ))) y J = (Ω (cP D' _ (star a • χ) * g'.b))⁻¹ * Ω (cP D' _ (star a • χ)) *
        Ω g'.b * (Ω 1)⁻¹ * vS (g'.s (star a • χ)) y J' := e₃
    rw [hx, cPoint_smul oa'] at e₅
    show _ = (Ω (cP D' _ χ * (gtSmul hG oa' a g').b))⁻¹ * Ω (cP D' _ χ) * Ω (gtSmul hG oa' a g').b * (Ω 1)⁻¹ * _
    rw [e₁, e₂, e₅, e₄, gtSmul_b]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
end GlobalTheory.ArcPull
