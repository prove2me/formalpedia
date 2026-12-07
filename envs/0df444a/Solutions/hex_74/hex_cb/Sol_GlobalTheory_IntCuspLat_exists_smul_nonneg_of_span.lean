-- Prove2me | solution 1 for GlobalTheory.IntCuspLat.exists_smul_nonneg_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:01.025457+00:00
-- url     : https://prove2.me/submissions/a0f972f4-c59c-4b26-b083-46612e704348

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_80.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FgLatOfOfLowerBound
import Definitions.hex_03.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfShortRule
import Definitions.hex_3d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnfoldingConstantTermsAgreeAtGoodEmbeddings
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsLeSpanShortThetaSeries
import Definitions.hex_80.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsVanishingOffFramesLeSpanShortTheta
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfSpan
import Theorems.hex_d1.hex_3c.Thm_GlobalTheory_IntCuspLat_exists_smul_mem
import Theorems.hex_88.hex_a2.Thm_GlobalTheory_IntCuspLat_mem_span_of_smul_mem
import Theorems.hex_a5.hex_83.Thm_GlobalTheory_IntCuspLat_exists_prime_mem
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_93.hex_53.Thm_Formalism_FG_InjVAux_HasOrd_mono
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_2f.hex_82.Thm_Formalism_L2_Pj_FJ_exists_smul_mem
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ff.hex_08.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_add
import Theorems.hex_bd.hex_24.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_zero
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_ConstTan_IsJet_add
import Theorems.hex_5d.hex_b1.Thm_GlobalTheory_CoreTrace_Rel_trans
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_FamGerm_Pt1_Transl_smul
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_48.hex_88.Thm_GlobalTheory_FramePull_ExpIntegral_add
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_55.hex_2e.Thm_GlobalTheory_HermTensorKernel_LocZero_add
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_65.hex_b0.Thm_GlobalTheory_MatChain_Tan_add
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_b6.hex_ed.Thm_GlobalTheory_NatFun_HasCharts_mono
import Theorems.hex_d5.hex_82.Thm_GlobalTheory_PlaceInt_LocBasis_exists_prime_mem
import Theorems.hex_d9.hex_70.Thm_GlobalTheory_PullExpField_IsBC_smul
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_48.hex_d1.Thm_GlobalTheory_SW_HeckeId_Hyp_smul_mem
import Theorems.hex_36.hex_a7.Thm_GlobalTheory_SW_KernSum_Tame_add
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_8a.hex_f1.Thm_GlobalTheory_SegreCoord_Loc_smul
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_b5.hex_14.Thm_GlobalTheory_Up_BlockConst_add
import Theorems.hex_1f.hex_f6.Thm_GlobalTheory_Up_FreeBall_mono
import Theorems.hex_64.hex_f7.Thm_GlobalTheory_Up_IsPole_mono
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_41.hex_0f.Thm_P2M_GlobalTheory_SecTie_Comparison__smul_8a246b6f0b22
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_c8.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_exists_smul_mem
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_82.hex_1c.Thm_UpperTheory_Reformulated_B_LocalSituation_exists_smul_mem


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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IntCuspLat
variable {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra K R] [Algebra (𝓞 K) R]
  [IsScalarTower (𝓞 K) K R] {Vs : HeightOneSpectrum (𝓞 K) → Set (R → EReal)}
namespace GlobalTheory.IntCuspLat
theorem _root_.solution (hV : ∀ la, ∀ v ∈ Vs la, IsVal la v) (Gen : ℕ → Set R) {f : R}
    (hf : ∀ b, 0 < b → f ∈ Submodule.span K (Gen b))
    (hG : ∀ b, 0 < b → ∀ g ∈ Gen b, ∃ (t : K) (N : ℕ), t ≠ 0 ∧ 0 < N ∧ ∀ la (ℓ : ℕ), ℓ.Prime →
      (ℓ : 𝓞 K) ∈ la.asIdeal → (ℓ ∣ b ∨ ¬ ℓ ∣ N) → ∀ v ∈ Vs la, 0 ≤ v (t • g)) :
    ∃ s : 𝓞 K, s ≠ 0 ∧ ∀ la, ∀ v ∈ Vs la, 0 ≤ v (s • f) := by
  let I : ℕ → Submodule K R := fun N => Submodule.span K
    (intOn hV fun la => ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : 𝓞 K) ∈ la.asIdeal ∧ ¬ ℓ ∣ N : Set R)
  have mono : ∀ {N N' : ℕ}, N ∣ N' → I N ≤ I N' := fun h =>
    Submodule.span_mono fun g hg la ⟨ℓ, h1, h2, h3⟩ => hg la ⟨ℓ, h1, h2, fun h4 => h3 (h4.trans h)⟩
  have h1 : ∀ g ∈ Submodule.span K (Gen 1), ∃ N, 0 < N ∧ g ∈ I N := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨t, N, ht, hN, h⟩ := hG 1 one_pos g hg
      exact ⟨N, hN, mem_span_of_smul_mem ht fun la ⟨ℓ, a, b, c⟩ => h la ℓ a b (Or.inr c)⟩
    | zero => exact ⟨1, one_pos, zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, hN, hx⟩ := hx
      obtain ⟨N', hN', hy⟩ := hy
      exact ⟨N * N', Nat.mul_pos hN hN', add_mem (mono (dvd_mul_right _ _) hx) (mono (dvd_mul_left _ _) hy)⟩
    | smul a x _ hx =>
      obtain ⟨N, hN, hx⟩ := hx
      exact ⟨N, hN, Submodule.smul_mem _ a hx⟩
  obtain ⟨N, hN, h2⟩ := h1 f (hf 1 one_pos)
  have h3 : f ∈ Submodule.span K (intOn hV fun la => ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : 𝓞 K) ∈ la.asIdeal ∧ ℓ ∣ N : Set R) := by
    refine Submodule.span_le.2 (fun g hg => ?_) (hf N hN)
    obtain ⟨t, N', ht, -, h⟩ := hG N hN g hg
    exact mem_span_of_smul_mem ht fun la ⟨ℓ, a, b, c⟩ => h la ℓ a b (Or.inl c)
  obtain ⟨s, hs, h4⟩ := exists_smul_mem h2
  obtain ⟨s', hs', h5⟩ := exists_smul_mem h3
  refine ⟨s * s', mul_ne_zero hs hs', fun la v hv => ?_⟩
  obtain ⟨ℓ, hℓ, hm⟩ := exists_prime_mem la
  by_cases hd : ℓ ∣ N
  · rw [mul_smul]
    exact nonneg_smul hV hv s (h5 la ⟨ℓ, hℓ, hm, hd⟩ v hv)
  · rw [mul_comm, mul_smul]
    exact nonneg_smul hV hv s' (h4 la ⟨ℓ, hℓ, hm, hd⟩ v hv)
end GlobalTheory.IntCuspLat
