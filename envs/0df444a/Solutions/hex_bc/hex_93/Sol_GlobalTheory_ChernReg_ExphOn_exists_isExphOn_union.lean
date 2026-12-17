-- Prove2me | solution 1 for GlobalTheory.ChernReg.ExphOn.exists_isExphOn_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:44:32.096556+00:00
-- url     : https://prove2.me/submissions/9cce3f24-2e16-47ca-ba3c-550870ed0ff3

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_52.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenClosureSubset
import Definitions.hex_3b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmoothBumpInChartStatement
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialControlUniformDeltaStatement
import Definitions.hex_3e.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialControlGlueLeftStatement
import Definitions.hex_9f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialControlGlueRightStatement
import Definitions.hex_87.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAtLine
import Definitions.hex_9d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOnUnion
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_40.hex_04.Thm_GlobalTheory_ChernReg_ExphOn_exists_ball_subset
import Theorems.hex_3c.hex_a1.Thm_GlobalTheory_ChernReg_ExphOn_exists_open_closure_subset
import Theorems.hex_ac.hex_01.Thm_GlobalTheory_ChernReg_ExphOn_glue_jets
import Theorems.hex_05.hex_c2.Thm_GlobalTheory_ChernReg_ExphOn_glue_trans
import Theorems.hex_c3.hex_f9.Thm_GlobalTheory_ChernReg_ExphOn_glue_zero
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_2d.hex_6d.Thm_GlobalTheory_FieldModel_HasModel_glue
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7d.hex_08.Thm_GlobalTheory_GenericFreeness_IsBasisAway_union
import Theorems.hex_a4.hex_19.Thm_GlobalTheory_GlueTwoLB_glue
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_11.Thm_GlobalTheory_KS_GlueDer_glue
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_23.hex_96.Thm_GlobalTheory_RepUniq_NoZero_glue
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ab.hex_ea.Thm_GlobalTheory_SS_Smoothening_Cov_union
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_b2.hex_c2.Thm_GlobalTheory_T_exists_smooth_bump_in_chart
import Theorems.hex_ff.hex_49.Thm_GlobalTheory_T_exponential_control_glue_left
import Theorems.hex_d7.hex_cb.Thm_GlobalTheory_T_exponential_control_glue_right
import Theorems.hex_60.hex_9f.Thm_GlobalTheory_T_exponential_control_uniform_delta
import Theorems.hex_99.hex_94.Thm_GlobalTheory_UU_SymSec_glue
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChernReg GlobalTheory.ChernReg.ExphOn
open Set
namespace GlobalTheory.ChernReg.ExphOn
theorem _root_.solution : ∀ (k : Type) [CommRing k] (Y : Scheme.{0}) (p : Y ⟶ Sp k) (σ : k →+* ℂ) (d : ℕ) [SmoothOfRelativeDimension d p] [T2Space (CxPts p σ)] [CompactSpace (CxPts p σ)] (R : AnRead p σ d) (a : ChartForm p σ d), IsKaehlerForm R a → ∀ (c : AlgChart p σ d) (E E' : ChartMap p σ d) (W W' K K' : Set (CxPts p σ)) (ε ε' : ℝ), IsOpen W → IsOpen W' → W' ⊆ c.e.source → IsCompact K → IsCompact K' → K ⊆ W → K' ⊆ W' → 0 < ε → 0 < ε' → ExphOn.IsExphOn a E W ε → ExphOn.IsExphOn a E' W' ε' → ∃ (E'' : ChartMap p σ d) (W'' : Set (CxPts p σ)) (ε'' : ℝ), IsOpen W'' ∧ K ∪ K' ⊆ W'' ∧ 0 < ε'' ∧ ExphOn.IsExphOn a E'' W'' ε'' := by
  intro k _ Y p σ d _ _ _ R a ha c E E' W W' K K' ε ε' hW hW' hW'c hK hK' hKW hK'W' hε hε' hE hE'
  obtain ⟨W₀, hW₀o, hKW₀, hW₀W⟩ := exists_open_closure_subset hK hW hKW
  obtain ⟨O₁, hO₁o, hK'O₁, hO₁W'⟩ := exists_open_closure_subset hK' hW' hK'W'
  obtain ⟨ρ, hρc, hρs, hρ01, hρ1, hρsupp⟩ :=
    GlobalTheory.T.exists_smooth_bump_in_chart k Y p σ d c (closure O₁) W' isClosed_closure.isCompact hW' hO₁W' hW'c
  have hW₀W' : W₀ ⊆ W := subset_closure.trans hW₀W
  have hL : IsCompact (closure W₀ ∩ tsupport ρ) := (isClosed_closure.inter (isClosed_tsupport ρ)).isCompact
  have hLW : closure W₀ ∩ tsupport ρ ⊆ W := inter_subset_left.trans hW₀W
  have hLs : closure W₀ ∩ tsupport ρ ⊆ c.e.source := inter_subset_right.trans (hρsupp.trans hW'c)
  obtain ⟨r, hr, hball⟩ := exists_ball_subset c hL hLs
  obtain ⟨δ₁, hδ₁, h₁⟩ := GlobalTheory.T.exponential_control_uniform_delta k Y p σ d R a ha E W ε hε hE c _ r hL hLW hLs hr
  obtain ⟨δ₂, hδ₂, h₂⟩ := GlobalTheory.T.exponential_control_uniform_delta k Y p σ d R a ha E' W' ε' hε' hE' c (tsupport ρ) r
    (isClosed_tsupport ρ).isCompact hρsupp (hρsupp.trans hW'c) hr
  have hε₁ : min (min ε ε') (min δ₁ δ₂) ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : min (min ε ε') (min δ₁ δ₂) ≤ ε' := (min_le_left _ _).trans (min_le_right _ _)
  have hε₃ : min (min ε ε') (min δ₁ δ₂) ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₄ : min (min ε ε') (min δ₁ δ₂) ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hO1 : ∀ y ∈ O₁, ρ y = 1 := fun y hy => hρ1 y (subset_closure hy)
  have hb : ∀ y ∈ W₀ ∩ tsupport ρ, Metric.ball (c.e y) r ⊆ c.e.target :=
    fun y hy => hball y ⟨subset_closure hy.1, hy.2⟩
  have hE1 : ∀ c₀ : AlgChart p σ d, ∀ y ∈ W₀ ∩ tsupport ρ, y ∈ c₀.e.source → ∀ ξ,
      a c₀ y ξ < min (min ε ε') (min δ₁ δ₂) → E c₀ y ξ ∈ c.e.source ∧ c.e (E c₀ y ξ) ∈ Metric.ball (c.e y) r :=
    fun c₀ y hy h0 ξ hξ => h₁ c₀ y ⟨subset_closure hy.1, hy.2⟩ h0 ξ (hξ.trans_le hε₃)
  have hE2 : ∀ c₀ : AlgChart p σ d, ∀ y ∈ tsupport ρ, y ∈ c₀.e.source → ∀ ξ,
      a c₀ y ξ < min (min ε ε') (min δ₁ δ₂) → E' c₀ y ξ ∈ c.e.source ∧ c.e (E' c₀ y ξ) ∈ Metric.ball (c.e y) r :=
    fun c₀ y hy h0 ξ hξ => h₂ c₀ y hy h0 ξ (hξ.trans_le hε₄)
  have hρW : ∀ y, ρ y ≠ 0 → y ∈ W' := fun y h => hρsupp (subset_tsupport _ h)
  refine ⟨glue c ρ E E', W₀ ∪ O₁, min (min ε ε') (min δ₁ δ₂), hW₀o.union hO₁o,
    union_subset_union hKW₀ hK'O₁, lt_min (lt_min hε hε') (lt_min hδ₁ hδ₂), ?_⟩
  exact ⟨glue_trans c ρ hE.trans hE'.trans,
    GlobalTheory.T.exponential_control_glue_left k Y p σ d a c E E' ρ W W' W₀ O₁ ε ε' _ r hE hE' hW₀o hO₁o hW₀W' (subset_closure.trans hO₁W') hρc hρ01 hO1
      hρsupp hW'c hε₁ hε₂ hb hE1 hE2,
    GlobalTheory.T.exponential_control_glue_right k Y p σ d a c E E' ρ W W' W₀ O₁ ε ε' _ r hE hE' hW₀o hO₁o hW₀W' (subset_closure.trans hO₁W') hρc hρ01 hO1
      hρsupp hW'c hε₁ hε₂ hb hE1 hE2 hρs,
    glue_zero c hE.zero hE'.zero hW₀W' hO1 hρW hW'c,
    GlobalTheory.ChernReg.ExphOn.glue_jets k Y p σ d R a ha c E E' ρ W W' W₀ O₁ ε ε' hε hε' hE hE' hW₀W' (subset_closure.trans hO₁W') hO1 hρW hW'c⟩
end GlobalTheory.ChernReg.ExphOn
