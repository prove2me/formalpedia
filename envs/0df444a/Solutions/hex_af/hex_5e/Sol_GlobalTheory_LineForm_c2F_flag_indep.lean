-- Prove2me | solution 1 for GlobalTheory.LineForm.c2F_flag_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:40:35.984403+00:00
-- url     : https://prove2.me/submissions/c4a7917d-5586-4066-b2ac-d4ad9d951b2b

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_96.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormsFrameIndependentClosedStatement
import Definitions.hex_8e.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernFlagIndependent
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1c.hex_f1.Thm_GlobalTheory_ClsVal_Cmp_ReadsAlg_mono
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_ClsVal_Cmp_ValuesAlg_mono
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_41.hex_99.Thm_GlobalTheory_CovTop_Deep_Good_mono
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ex_Mono_mono
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_d0.hex_71.Thm_GlobalTheory_FlagBundle_Par_mono
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_5d.hex_3d.Thm_GlobalTheory_IsSmoothBlowupSeq_mono
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_b9.hex_8b.Thm_GlobalTheory_LineForm_mem_frameAt
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_7f.hex_c0.Thm_GlobalTheory_Mean4O_ObjOf_mono
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_Mem_Base_RootsIn_mono
import Theorems.hex_92.hex_c7.Thm_GlobalTheory_PolFan_IsPolFan_mono
import Theorems.hex_bd.hex_80.Thm_GlobalTheory_PolFan_NoSelfInt_mono
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_1d.hex_e0.Thm_GlobalTheory_Reg_atlas
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_c6.hex_02.Thm_GlobalTheory_T_chernForms_frame_independent_closed
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_87.hex_74.Thm_GlobalTheory_Vanishing_VanishesTo_mono
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_78.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_mono
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_83.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_pf
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineForm
open GlobalTheory.HermFrame Matrix
open scoped ComplexOrder
namespace GlobalTheory.LineForm
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) [IsIntegral X] (p : X ⟶ Sp k) (D : ℕ)
    (hX : IsRegVar p D) (σ : k →+* ℂ),
    ∀ (E : X.Modules) (h : VMetric p E 2) (H : h.IsCInf) (fl fl' : Vert.Flag E 2), c2F hX σ h fl = c2F hX σ h fl' := by
  intro k _ X _ p D hX σ E h H fl fl'
  have gf : ∀ (f : Vert.Flag E 2) (y z : CxPts p σ), z ∈ ptsIn p σ (frameAt f y).U →
      (h.met σ).gram (frameAt f y).frame z =
        ((h.met σ).G ((frameAt f y).mid (lineSC_shortExact f)) z).submatrix finSumFinEquiv finSumFinEquiv :=
    fun f y z hz => Met.gram_frame (S := lineSC f) (r := 1) (s := 1) (h.met σ) (lineSC_shortExact f) (frameAt f y) hz
  have pf : ∀ (f : Vert.Flag E 2) (y z : CxPts p σ), z ∈ ptsIn p σ (frameAt f y).U →
      ((h.met σ).gram (frameAt f y).frame z).PosDef :=
    fun f y z hz => Met.posDef_gram_frame (S := lineSC f) (r := 1) (s := 1) (h.met σ) (lineSC_shortExact f) (frameAt f y) hz
  have sf : ∀ (f : Vert.Flag E 2) (y : CxPts p σ) (i j : Fin 1 ⊕ Fin 1),
      (hX.atlas σ).SmoothOn (ptsIn p σ (frameAt f y).U) fun z => (h.met σ).gram (frameAt f y).frame z i j :=
    fun f y i j => hX.smoothOn (fun _ hz => Met.IsCInf.gram (H σ) (frameAt f y).frame hz) i j
  let ch : Bool × CxPts p σ → Chart E (1 + 1) := fun a =>
    cond a.1 ((frameAt fl a.2).mid (lineSC_shortExact fl)) ((frameAt fl' a.2).mid (lineSC_shortExact fl'))
  let G : Bool × CxPts p σ → CxPts p σ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := fun a =>
    cond a.1 ((h.met σ).gram (frameAt fl a.2).frame) ((h.met σ).gram (frameAt fl' a.2).frame)
  let U : Bool × CxPts p σ → Set (CxPts p σ) := fun a => ptsIn p σ (ch a).U
  let g : Bool × CxPts p σ → Bool × CxPts p σ → CxPts p σ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
    fun a b z => ((ch a).tr p σ (ch b) z).submatrix finSumFinEquiv finSumFinEquiv
  have hG : ∀ a, ∀ z ∈ U a, G a z = ((h.met σ).G (ch a) z).submatrix finSumFinEquiv finSumFinEquiv := by
    rintro ⟨b, y⟩ z hz
    cases b
    · exact gf fl' y z hz
    · exact gf fl y z hz
  have hUo : ∀ a, IsOpen (U a) := fun _ => isOpen_ptsIn _
  have hcov : ∀ y, ∃ a, y ∈ U a := fun y => ⟨(true, y), mem_frameAt fl y⟩
  have hholo : ∀ a b i j, (hX.atlas σ).HolOn (U a ∩ U b) fun z => g a b z i j := fun a b i j c =>
    (c.holo ((ch b).U ⊓ (ch a).U) (((ch a).isFrame.basis inf_le_right).repr
      (GlobalTheory.Twist.resM E inf_le_left ((ch b).e (finSumFinEquiv j))) (finSumFinEquiv i))).mono
      fun _ hv => ⟨hv.1, mem_ptsIn_inf.2 ⟨hv.2.2, hv.2.1⟩⟩
  have hsm : ∀ a i j, (hX.atlas σ).SmoothOn (U a) fun z => G a z i j := by
    rintro ⟨b, y⟩ i j
    cases b
    · exact sf fl' y i j
    · exact sf fl y i j
  have hpd : ∀ a, ∀ z ∈ U a, (G a z).PosDef := by
    rintro ⟨b, y⟩ z hz
    cases b
    · exact pf fl' y z hz
    · exact pf fl y z hz
  have htr : ∀ a b, ∀ z ∈ U a ∩ U b, G b z = chg (g a b z) (G a z) := by
    intro a b z hz
    rw [hG a z hz.1, hG b z hz.2, chg_submatrix, ← (h.met σ).trans _ _ z hz.1]
  have key := GlobalTheory.T.chernForms_frame_independent_closed (hX.atlas σ) U hUo hcov g hholo G hsm hpd htr 2
  funext x
  exact key.1 (true, x.pt) (false, x.pt) x (mem_frameAt fl x.pt) (mem_frameAt fl' x.pt)
end GlobalTheory.LineForm
