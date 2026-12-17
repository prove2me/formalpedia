-- Prove2me | solution 1 for PositivityTheory.PrwZar.Z2.lam_self_add_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:19.070665+00:00
-- url     : https://prove2.me/submissions/dba7dd87-da52-46d5-a69f-42f943f3217d

import Mathlib
import Definitions.hex_7b.hex_09.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_IsPolarisationOfRelAmple
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_9f.hex_e2.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_FibAmpleD
import Definitions.hex_b6.hex_9f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_FibLamD
import Definitions.hex_c7.hex_59.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_PullPowAddInv
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_2c.hex_05.Thm_GlobalTheory_AbDual_evc_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_40.hex_d7.Thm_GlobalTheory_BundleForm_lam_one_right
import Theorems.hex_22.hex_fb.Thm_GlobalTheory_CechPic_cls_tens
import Theorems.hex_7c.hex_8f.Thm_GlobalTheory_CechPic_lam_one_right
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_e6.hex_a4.Thm_GlobalTheory_CubeDual_evc_lam
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_69.hex_da.Thm_GlobalTheory_DeRham_IsPolForm_pull_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_dd.hex_81.Thm_GlobalTheory_SharpAdjoint_isLB_linComb
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_c7.hex_66.Thm_GlobalTheory_TowerAlg_toBase_mul
import Theorems.hex_f1.hex_9f.Thm_GlobalTheory_UU_BiTransport_toBase_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_d6.hex_97.Thm_GlobalTheory_UU_TowerEx_toBase_mul
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5e.hex_3c.Thm_GlobalTheory_Vert_VertDiv_cls_eq_iff
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_8a.hex_ef.Thm_PositivityTheory_PrwZar_toBase_comp
import Theorems.hex_1b.hex_49.Thm_PositivityTheory_PrwZar_toBase_mul
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol sqToBase toBase)
attribute [local instance] Over.cartesianMonoidalCategory
namespace PositivityTheory.PrwZar.Z2
section Gen
variable {S' : Scheme.{0}}
end Gen
section Helpers
variable {S : Scheme.{0}} {Ω : Type} [Field Ω] (s : Sp Ω ⟶ S)
section Biadd
variable {A B : Over S} [GrpObj A] [GrpObj B] {P : LB (A ⊗ B).left} (hD : IsDual A B P)
  (hD' : IsDual B A (swap P)) {Y : Over S}
private theorem evc_mul_left' (a a' : Y ⟶ A) (b : Y ⟶ B) :
    evc hD.isLB (a * a') b = evc hD.isLB a b + evc hD.isLB a' b := by
  have hP := hD.isLB
  have hm := hD.additive Y a a' b
  have h1 : (ev P a b).IsLB := ReciprocityTheory.ChartRestriction.G.Geo.Tor.pull_isLB hP _
  have h2 : (ev P a' b).IsLB := ReciprocityTheory.ChartRestriction.G.Geo.Tor.pull_isLB hP _
  have h3 : (ev P (a * a') b).IsLB := ReciprocityTheory.ChartRestriction.G.Geo.Tor.pull_isLB hP _
  change cls (ev P (a * a') b) h3 = cls (ev P a b) h1 + cls (ev P a' b) h2
  rw [← cls_tens h1 h2 (isLB_tens h1 h2)]
  exact (cls_eq_iff _ _).2 hm
end Biadd
section LPart
variable {A B : Over S} [GrpObj A] [GrpObj B] {P : LB (A ⊗ B).left} (hD : IsDual A B P)
  (hD' : IsDual B A (swap P)) (l : A ⟶ B) [IsMonHom l] (L : LB ((Over.pullback s).obj A).left) (hL : L.IsLB)
  (e : LBIso ((ev P (fst A A) (snd A A ≫ l)).pull (sqToBase A s)) (abelian₂ ((Over.pullback s).obj A) L))
  {T : Over (Sp Ω)}
private theorem lam_eq_evc_toBase_of_isDual (e' : LBIso ((ev P (fst A A) (snd A A ≫ l)).pull (sqToBase A s)) (abelian₂ ((Over.pullback s).obj A) L))
    (x y : T ⟶ (Over.pullback s).obj A) :
    lam (cls L hL) x y = evc hD.isLB (toBase A s x) (toBase A s y ≫ l) := by
  have hP : (abelian₂ ((Over.pullback s).obj A) L).IsLB := LB.isLB_linComb hL _ _
  have hM : (ev P (fst A A) (snd A A ≫ l)).IsLB := ReciprocityTheory.ChartRestriction.G.Geo.Tor.pull_isLB hD.isLB _
  have hM' : ((ev P (fst A A) (snd A A ≫ l)).pull (sqToBase A s)).IsLB :=
    ReciprocityTheory.ChartRestriction.G.Geo.Tor.pull_isLB hM _
  have h1 : cls _ hP = cls _ hM' := ((cls_eq_iff hM' hP).2 e').symm
  have hx := toBase_comp s A (lift x y) (fst _ _)
  have hy := toBase_comp s A (lift x y) (snd _ _)
  rw [lift_fst] at hx
  rw [lift_snd] at hy
  have key : (lift x y).left ≫ sqToBase A s = (lift (toBase A s x) (toBase A s y)).left := by
    rw [hx, hy, ← comp_lift, Over.comp_left]
    rfl
  rw [← GlobalTheory.CubeDual.evc_lam hL hP]
  change pull (lift x y).left (cls _ hP) =
    pull (lift (toBase A s x) (toBase A s y ≫ l)).left (cls P hD.isLB)
  rw [h1]
  change pull (lift x y).left (pull (sqToBase A s) (pull (lift (fst A A) (snd A A ≫ l)).left
    (cls P hD.isLB))) = _
  rw [← pull_comp, ← pull_comp, key, ← Over.comp_left, comp_lift, lift_fst, lift_snd_assoc]
private theorem lam_mul_right_zarhin_trick (hD0 : IsDual A B P) (hD1 : IsDual B A (swap P)) (e' : LBIso ((ev P (fst A A) (snd A A ≫ l)).pull (sqToBase A s)) (abelian₂ ((Over.pullback s).obj A) L))
    (x y y' : T ⟶ (Over.pullback s).obj A) :
    lam (cls L hL) x (y * y') = lam (cls L hL) x y + lam (cls L hL) x y' := by
  rw [lam_eq_evc_toBase_of_isDual (hD := hD0) (e' := e'), lam_eq_evc_toBase_of_isDual (hD := hD0) (e' := e'),
    lam_eq_evc_toBase_of_isDual (hD := hD0) (e' := e'), toBase_mul]
  have hm : (toBase A s y * toBase A s y') ≫ l = (toBase A s y ≫ l) * (toBase A s y' ≫ l) :=
    map_mul (IsMonHom.monoidHom l _) _ _
  rw [hm, ← evc_swap hD0.isLB hD1.isLB, evc_mul_left' hD1, evc_swap hD0.isLB hD1.isLB,
    evc_swap hD0.isLB hD1.isLB]
end LPart
end Helpers
variable {S : Scheme.{0}} {A B : Over S} [GrpObj A] [GrpObj B] [IsCommMonObj A] [IsCommMonObj B]
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
end PositivityTheory.PrwZar.Z2
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol sqToBase toBase)
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.PrwZar PositivityTheory.PrwZar.Z2
variable {S : Scheme.{0}} {Ω : Type} [Field Ω] (s : Sp Ω ⟶ S)
variable {A B : Over S} [GrpObj A] [GrpObj B] {P : LB (A ⊗ B).left} (hD : IsDual A B P)
  (hD' : IsDual B A (swap P)) (l : A ⟶ B) [IsMonHom l] (L : LB ((Over.pullback s).obj A).left) (hL : L.IsLB)
  (e : LBIso ((ev P (fst A A) (snd A A ≫ l)).pull (sqToBase A s)) (abelian₂ ((Over.pullback s).obj A) L))
  {T : Over (Sp Ω)}
include e hD hD'
namespace PositivityTheory.PrwZar.Z2
theorem _root_.solution (q : T ⟶ (Over.pullback s).obj A) :
    lam (cls L hL) q q + lam (cls L hL) q q⁻¹ = 0 := by
  rw [← lam_mul_right_zarhin_trick (hL := hL) (hD0 := hD) (hD1 := hD') (e' := e), mul_inv_cancel, lam_one_right]
end PositivityTheory.PrwZar.Z2
