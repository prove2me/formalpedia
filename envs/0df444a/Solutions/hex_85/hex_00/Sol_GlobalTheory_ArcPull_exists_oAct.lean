-- Prove2me | solution 1 for GlobalTheory.ArcPull.exists_oAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:36:26.097781+00:00
-- url     : https://prove2.me/submissions/20e14ca6-f215-42e5-9ced-fc64a5d88881

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Theorems.hex_9b.hex_7f.Thm_GlobalTheory_ArcPull_ros_val
import Theorems.hex_e0.hex_16.Thm_GlobalTheory_ArcPull_tau_val
import Theorems.hex_b8.hex_a7.Thm_GlobalTheory_ArcPull_fracMap_sq
import Theorems.hex_df.hex_6e.Thm_GlobalTheory_ArcPull_cPoint_proj
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_75.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_polOActPull
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'}
variable {D : DegPre R} {D' : DegPre R'} (hD : IsPullDeg φ D D')
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] [Module O D'.X]
namespace GlobalTheory.ArcPull
theorem _root_.solution (hG : GlobalFnsSt) (hφ : Function.Injective φ) (oa : D.OAct O)
    (hx : ∀ (a : O) y, hD.xe (a • y) = a • hD.xe y) :
    ∃ oa' : D'.OAct O, ∀ a, (oa'.onB.act a).left ≫ proj hD = proj hD ≫ (oa.onB.act a).left := by
  have gp := pull_grp hD
  obtain ⟨o, ho⟩ := polOActPull _ _ _ D.P D'.P _ gp (LBIso.symm ⟨hD.w, hD.w_gen⟩) O oa.onB
  have cl : ∀ (a : O) y, D'.c (a • y) = D'.c y ≫ o.act a := fun a y => by
    refine Over.OverMorphism.ext (gp.1.hom_ext ?_ (by rw [Over.w, Over.w]))
    rw [hD.c_pr, hx, oa.c_lin, Over.comp_left, Over.comp_left, Category.assoc, ho, ← Category.assoc (D'.c y).left,
      hD.c_pr, Category.assoc]
  refine ⟨⟨o, cl, fun a u' hu' h₀ y y' => corr_of_val D'.P.isLB fun z J' hJ' => ?_⟩, ho⟩
  obtain ⟨J, hJ⟩ := DegPull.exists_good' D.P.isLB z
  have := oa.onB.hom a
  have := oa.onB.hom (star a)
  have := o.hom a
  have := o.hom (star a)
  obtain ⟨u, hu, u₀⟩ := exists_ros hG D.P.isAb D.P.isLB _ _ (oa.onB.rosati a)
  have sq := fracMap_sq hφ
  have hh : (TK R').hom ≫ spMap φ = genMap hφ ≫ (TK R).hom := (Category.id_comp _).symm.trans sq
  have e := val_corr hJ (oa.tau_bal a u hu u₀ (hD.xe y) (hD.xe y')) (genMap hφ)
  have v := ros_val hG gp D'.P.isAb D.P.isLB D'.P.isLB hD.w_gen (ho a) (ho (star a)) ⟨hu, u₀⟩ ⟨hu', h₀⟩
    (cP D' (TK R') y) (cP D' (TK R') y') (genMap hφ ≫ D.pt2 (hD.xe y) (hD.xe y'))
    ((cPoint_proj hD _ hh y).trans (by
      rw [Category.assoc, DegPre.pt2, ← Over.comp_left, lift_fst]; rfl))
    ((cPoint_proj hD _ hh y').trans (by
      rw [Category.assoc, DegPre.pt2, ← Over.comp_left, lift_snd]; rfl)) hJ hJ'
  have cs : ∀ (a : O) y, cP D' (TK R') y ≫ o.act a = cP D' (TK R') (a • y) := fun a y => by
    rw [cP, cP, cl, Category.assoc]
  rw [cs, cs, ← cPoint_add, ← cPoint_add] at v
  rw [val_mul hJ, val_pull hJ, v] at e
  beta_reduce at e
  rw [← hx, ← hx, tau_val hD _ _ sq hJ hJ', tau_val hD _ _ sq hJ hJ'] at e
  simp only [Category.id_comp] at e
  rw [val_mul hJ', val_pull hJ', Category.id_comp]
  have e' := congrArg Additive.ofMul e
  apply Additive.ofMul.injective
  have c₀ : ∀ x, (cP D' (TK R') x).left = D'.xK x := fun _ => rfl
  have c₁ : val₂ u' z J' (cP D' (TK R') y) (cP D' (TK R') y') = val u' (D'.pt2 y y') z J' := rfl
  simp only [ofMul_mul, ofMul_inv, c₀, c₁] at e' ⊢
  linear_combination (norm := abel) e'
end GlobalTheory.ArcPull
