-- Prove2me | solution 1 for GlobalTheory.ConstLie.Tr.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:46:15.562339+00:00
-- url     : https://prove2.me/submissions/37891f10-9cbf-4b6b-8411-ba43e3fa26e7

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_be.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LieEig
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_bb.hex_9f.Thm_GlobalTheory_ConstGrp_push_act
import Theorems.hex_4e.hex_13.Thm_GlobalTheory_ConstGrp_push_injective
import Theorems.hex_c3.hex_96.Thm_GlobalTheory_ConstGrp_ros_push
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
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
open GlobalTheory GlobalTheory.ConstLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusModel GlobalTheory.ConstFam
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀] {D : DegPre R} {D₀ : DegPre R₀}
  {f : R₀ →+* R} {φ : D.P.A.left ⟶ D₀.P.A.left}
variable {w : LB.Iso D.P.L (D₀.P.L.pull φ)}
variable {e : D₀.X → D.X}
namespace GlobalTheory.ConstLie
namespace Tr
theorem _root_.solution (hG : GlobalFnsSt) (gp : IsGrpPullback D.P.A D₀.P.A (spMap f) φ) (hw : w.IsGen)
    (he : Function.Surjective e)
    {O : Type} [CommRing O] [StarRing O] [Module O D.X] [Module O D₀.X] (oa : D.OAct O) (oa₀ : D₀.OAct O)
    (hl : ∀ (a : O) x, e (a • x) = a • e x) (ho : ∀ a, (oa.onB.act a).left ≫ φ = φ ≫ (oa₀.onB.act a).left) (a : O)
    {T : Over (Sp R)} {T₀ : Over (Sp R₀)} {h : T.left ⟶ T₀.left} (hh : h ≫ T₀.hom = T.hom ≫ spMap f)
    {g g' : GtPt D T} {g₀ g₀' : GtPt D₀ T₀} (r : Tr w e h g g₀) (r' : Tr w e h g' g₀')
    (h₀ : FormalPoint.IsSmulPt oa₀ a g₀ g₀') : FormalPoint.IsSmulPt oa a g g' := by
  have := oa.onB.hom a
  have := oa.onB.hom (star a)
  have := oa₀.onB.hom a
  have := oa₀.onB.hom (star a)
  let ρ : Over.mk (T.hom ≫ spMap f) ⟶ T₀ := Over.homMk h hh
  have r₁ : pushHom gp T g.b = ρ ≫ g₀.b := Over.OverMorphism.ext ((r 0).1 2)
  have r₁' : pushHom gp T g'.b = ρ ≫ g₀'.b := Over.OverMorphism.ext ((r' 0).1 2)
  have hc : ∀ x, pushHom gp T (cP D T (e x)) = cP D₀ _ x := fun x =>
    (Over.OverMorphism.ext ((r x).1 1)).trans (comp_cP D₀ ρ x)
  have hr := oa₀.onB.rosati (star a)
  rw [star_star] at hr
  obtain ⟨u₀, hu₀, n₀⟩ := exists_ros hG D₀.P.isAb D₀.P.isLB _ _ hr
  have hb : g'.b = g.b ≫ oa.onB.act a := ConstGrp.push_injective gp T (by
    rw [ConstGrp.push_act gp (ho a), r₁, r₁', h₀.1, Category.assoc])
  refine ⟨hb, fun u hu n χ => corr_of_val D.P.isLB fun z J' hJ' => ?_⟩
  obtain ⟨x, rfl⟩ := he χ
  obtain ⟨J, hJ⟩ := exists_good' D₀.P.isLB z
  have k := (val_smul oa₀ a g₀ u₀ x ρ hJ).symm.trans (val_corr hJ (h₀.2 u₀ hu₀ n₀ x) ρ.left)
  have c := ConstGrp.ros_push gp hG D.P.isAb D₀.P.isLB D.P.isLB ((isGen_iff w).1 hw) (ho (star a)) (ho a) u₀ hu₀ n₀
    u hu n (cP D T (e x)) g.b hJ hJ' (wVal w z J J') (fun _ => rfl)
  rw [hc, r₁] at c
  have b := (r (star a • x)).2 _ (𝟙 _) z J J' hJ hJ'
  have b' := (r' x).2 _ (𝟙 _) z J J' hJ hJ'
  simp only [Category.id_comp] at b b'
  rw [prod_pt _ _ (wVal w z J J')] at b b'
  have k' := (congrArg₂ (fun a b : (T.left.presheaf.stalk z)ˣ => a * b) b c).symm.trans (k.trans b')
  beta_reduce at k'
  refine (val_smul' oa a g u (e x) hJ').trans ?_
  rw [hl] at k'
  generalize val (g'.s (e x)) (𝟙 _) z J' = s' at k' ⊢
  rw [hb, TorusExt.cPoint_smul oa] at k'
  apply Additive.ofMul.injective
  have k'' := congrArg Additive.ofMul k'
  simp only [ofMul_mul, ofMul_inv] at k'' ⊢
  linear_combination (norm := abel) k''
end Tr
end GlobalTheory.ConstLie
