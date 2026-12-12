-- Prove2me | solution 1 for GlobalTheory.HTSheaf.pb_pb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:11:25.537797+00:00
-- url     : https://prove2.me/submissions/821e4006-fada-4476-9dee-eb48b8a1398b

import Mathlib
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PairVEqZeroOfMemLieSpan
import Definitions.hex_9a.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsFiniteQCHomModOfExact
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_91.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppLESecEpsZeroEpsFn
import Definitions.hex_c7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSurjective
import Definitions.hex_81.hex_49.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SplitMapEqZeroOfMemAnn
import Theorems.hex_60.hex_03.Thm_GlobalTheory_HTSheaf_pb_apply
import Theorems.hex_fa.hex_f3.Thm_GlobalTheory_HTSheaf_pb_resM
import Theorems.hex_10.hex_56.Thm_GlobalTheory_HTSheaf_resM_pb
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_AmpleLocal_pb_apply
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_bd.hex_19.Thm_GlobalTheory_Conormal_IsChart_d_surjective
import Theorems.hex_46.hex_b3.Thm_GlobalTheory_Conormal_exists_isChart
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_82.hex_83.Thm_GlobalTheory_HTLat_OmegaRank_Corr_one
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_69.hex_5e.Thm_GlobalTheory_PrimeSection_appLE_appLE
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_50.hex_0a.Thm_GlobalTheory_SS_ArcInf_exists_isChart
import Theorems.hex_67.hex_fc.Thm_GlobalTheory_SameZeroScheme_appLE_appLE
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_40.hex_26.Thm_GlobalTheory_ZM_RepBC_appLE_appLE
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections freeModule sectionsHom freeBasis)
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.DualPull
open GlobalTheory.LocM (modN modNMap π_modNMap nsmul_id_modN)
open GlobalTheory GlobalTheory.HTSheaf
variable {S S' S'' : Scheme.{0}} {G : Over S} {G' : Over S'} {G'' : Over S''} [GrpObj G] [GrpObj G'] [GrpObj G'']
  {f : S' ⟶ S} {φ : G'.left ⟶ G.left} {g : S'' ⟶ S'} {ψ : G''.left ⟶ G'.left}
  (h : IsGrpPullback G' G f φ) {V V' : S.Opens} {T T' : S'.Opens}
variable [QuasiSeparated G.hom]
namespace GlobalTheory.HTSheaf
theorem _root_.solution (h' : IsGrpPullback G'' G' g ψ) {k : S'' ⟶ S} {χ : G''.left ⟶ G.left} (h'' : IsGrpPullback G'' G k χ)
    (hk : g ≫ f = k) (hχ : ψ ≫ φ = χ) {W : S''.Opens} (e : T ≤ f ⁻¹ᵁ V) (e' : W ≤ g ⁻¹ᵁ T) (e'' : W ≤ k ⁻¹ᵁ V)
    (s : Γ(omega G, V)) : pb h' e' (pb h e s) = pb h'' e'' s := by
  subst hk hχ
  have H (x : W) := Conormal.exists_isChart (sec_hom (MonObj.one (X := G))) (V := V) (x := (g ≫ f) x.1) (e'' x.2)
  choose U B hx hU c using H
  refine Twist.sec_ext_of_cover (fun x : W => W ⊓ (g ≫ f) ⁻¹ᵁ U x) (fun _ => inf_le_left)
    (fun x hxW => Opens.mem_iSup.2 ⟨⟨x, hxW⟩, hxW, hx _⟩) fun x => ?_
  obtain ⟨a, ha⟩ := (c x).d_surjective (sec_hom (MonObj.one (X := G))) (resM _ (hU x) s)
  have k₁ : T ⊓ f ⁻¹ᵁ U x ≤ f ⁻¹ᵁ U x := inf_le_right
  have k₂ : W ⊓ (g ≫ f) ⁻¹ᵁ U x ≤ g ⁻¹ᵁ (T ⊓ f ⁻¹ᵁ U x) := inf_le_inf e' le_rfl
  have k₃ := Conormal.le_of_sq (unitSec_comp h) (c x).le k₁
  have k₄ := Conormal.le_of_sq (unitSec_comp h') k₃ k₂
  calc _ = pb h' k₂ (pb h k₁ (resM _ (hU x) s)) := by
        rw [resM_pb, pb_resM, ← resM_pb h e inf_le_left, pb_resM]
    _ = pb h'' inf_le_right (resM _ (hU x) s) := by
        rw [← show dUnit G (c x).le a = resM (omega G) (hU x) s from ha, pb_apply h, omegaBase_dUnit h _ _ k₃ le_rfl, pb_apply, omegaBase_dUnit h' _ _ k₄ le_rfl, pb_apply,
          omegaBase_dUnit h'' _ _ (W' := ψ ⁻¹ᵁ φ ⁻¹ᵁ B x) k₄ le_rfl]
        exact congrArg _ (Conormal.appLE_appLE rfl _ _ _ a)
    _ = _ := by rw [resM_pb, pb_resM]
end GlobalTheory.HTSheaf
