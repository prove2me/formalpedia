-- Prove2me | solution 1 for GlobalTheory.SurfLimit.tendsto_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T07:17:20.08348+00:00
-- url     : https://prove2.me/submissions/590596a2-569b-40a7-a752-af76414e036d

import Mathlib
import Definitions.hex_66.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalFlagBundleExistsStatement
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_a8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyValueUnique
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSectionLiftsMetric
import Definitions.hex_c2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularCoverDegreeOmega
import Definitions.hex_36.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCh2Deg
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHodgeCh2Omega
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullRegCoverIsCInf
import Definitions.hex_ee.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagValueSecondChernDegreeStatement
import Definitions.hex_71.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexDegreeEqDeterminantStatement
import Definitions.hex_1a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionLimitStatement
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineFamilyConvergenceStatement
import Definitions.hex_70.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalBaseCharZeroSectionsStatement
import Definitions.hex_26.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricPullbackPolarizedStatement
import Definitions.hex_0e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeMetricFamilyLimitStatement
import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_e5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanValueLimitDegree
import Theorems.hex_72.hex_7c.Thm_GlobalTheory_SurfLimit_charZero_clo
import Theorems.hex_43.hex_8a.Thm_GlobalTheory_SurfLimit_tendsto_regSurf
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_f3.hex_66.Thm_GlobalTheory_ArcQ_TanPart_IsMul_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_33.hex_35.Thm_GlobalTheory_ConstTan_IsJet_const_mul
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_3d.hex_5a.Thm_GlobalTheory_CoverHodge_cxDeg_pull
import Theorems.hex_aa.hex_2d.Thm_GlobalTheory_CoverHodge_eq_deg_mul
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_f5.hex_1c.Thm_GlobalTheory_DRFlag_IntStep_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_93.hex_94.Thm_GlobalTheory_DetExtendZero_IsExtValue_change
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_66.hex_42.Thm_GlobalTheory_FlagChain_Le_trans
import Theorems.hex_25.hex_13.Thm_GlobalTheory_FlagChain_Same_le
import Theorems.hex_0b.hex_df.Thm_GlobalTheory_FlagChain_Same_trans
import Theorems.hex_70.hex_53.Thm_GlobalTheory_FlagEmb_LeftInv_change
import Theorems.hex_d5.hex_f0.Thm_GlobalTheory_FlagLocal_Same_pull
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_76.hex_65.Thm_GlobalTheory_GoodMetric_ChernLin_Compat_const_mul
import Theorems.hex_f3.hex_3f.Thm_GlobalTheory_GoodMetric_ChernLin_Meas_const_mul
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_b9.hex_3a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CovariantSecondFundamentalForm_SameJet_val
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_24.hex_35.Thm_GlobalTheory_IsArithVar_of_isClosedImmersion
import Theorems.hex_15.hex_56.Thm_GlobalTheory_IsPshC2On_const_mul
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_21.hex_f3.Thm_GlobalTheory_IsometryPullback_isIsometry_pull
import Theorems.hex_87.hex_a9.Thm_GlobalTheory_IsometryPullback_isIsometry_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_35.hex_ec.Thm_GlobalTheory_LineNorm_Glue_IsChart_pull
import Theorems.hex_04.hex_28.Thm_GlobalTheory_LineNorm_Good_change
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_68.hex_49.Thm_GlobalTheory_Mean4O_Cover_deg_pos
import Theorems.hex_00.hex_98.Thm_GlobalTheory_Mean4O_ReadsProj_HalfWeight_dual
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f4.hex_98.Thm_GlobalTheory_NefCurveTest_CurveTest_pull
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_62.hex_5a.Thm_GlobalTheory_ProjVar_Var_ample_deg_pos
import Theorems.hex_fc.hex_5b.Thm_GlobalTheory_RegCoverExists_nonempty_regCover
import Theorems.hex_4a.hex_7a.Thm_GlobalTheory_RegCover_deg_pos
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_d3.hex_06.Thm_GlobalTheory_ShFam_Pad_CoordAt_const_mul
import Theorems.hex_02.hex_36.Thm_GlobalTheory_ShFam_Pad_FibCrv_deg_pos
import Theorems.hex_b5.hex_3e.Thm_GlobalTheory_ShFam_Pad_IsBetti_const_mul
import Theorems.hex_23.hex_e0.Thm_GlobalTheory_ShFam_Pad_IsCoord_const_mul
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_eb.hex_7a.Thm_GlobalTheory_T_complex_degree_eq_determinant
import Theorems.hex_53.hex_ea.Thm_GlobalTheory_T_flag_value_second_chern_degree
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_08.hex_5b.Thm_GlobalTheory_TriangularFrames_IsTriangular_isVB
import Theorems.hex_6a.hex_69.Thm_GlobalTheory_TrueGeo_ArUniq_Reads_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5a.hex_c5.Thm_GlobalTheory_VMetric_IsCInfNorm_exists_isCh2Deg
import Theorems.hex_d3.hex_36.Thm_GlobalTheory_VMetric_IsCInf_isCInfNorm
import Theorems.hex_18.hex_f6.Thm_GlobalTheory_VMetric_exists_isCh2Deg
import Theorems.hex_15.hex_d7.Thm_GlobalTheory_VMetric_isIsometry_pull_id_comp
import Theorems.hex_7c.hex_a9.Thm_GlobalTheory_VdmWd_dim_clo
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_1c.hex_c7.Thm_GlobalTheory_cxDeg_congr
import Theorems.hex_03.hex_2a.Thm_P2M_GlobalTheory_VdmWd_red__clo_aca10159f173
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.MetFam GlobalTheory.ShFam GlobalTheory.Toroidal GlobalTheory.CxPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SurfLimit
namespace GlobalTheory.SurfLimit
theorem _root_.solution : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → RegularAlteration → ∀ r : ℝ, Ch2Const r → OnObj fun _ O _ _ _ _ => ∀ c (M : DRBase O c) (I : M.Emb) (z : M.B), I.Good z 0 → CharZero (M.B.residueField z) → Tendsto (fun R => M.val R z 0) atTop (𝓝 (r * (M.deg z 1 : ℝ))) := by
  intro _ HP HH HR r hr D O _ _ _ _ _ _ c M I z hz hch
  have hS : IsArithVar (redι (clo z) ≫ M.q) 1 :=
    M.ar.of_isClosedImmersion _ (charZero_clo z) ((VdmWd.dim_clo z).trans hz.1)
  have hcov := RegCoverExists.nonempty_regCover HR
  obtain ⟨C⟩ := hcov _ _ _ hS
  have hbd (y : M.B) (hy : y ∈ closure {z}) : M.b y ∈ abLocus O.s.T.Z.t.G := by
    by_contra hn
    have : Nonempty (I.f '' (closure {z} ∩ M.bd)) := ⟨⟨_, y, ⟨hy, hn⟩, rfl⟩⟩
    obtain ⟨u⟩ := this
    have : Nonempty (TopologicalSpace.IrreducibleCloseds (I.f '' (closure {z} ∩ M.bd))) :=
      ⟨⟨closure {u}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    have h₁ : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (I.f '' (closure {z} ∩ M.bd)) := Order.krullDim_nonneg
    have h₂ := (add_le_add_left h₁ 3).trans hz.2.1
    exact absurd h₂ (by decide)
  choose a ha using fun R => VMetric.exists_isCh2Deg HP.p4 _ _ _ (hcov _) hS _ _
    (((M.h R).pull M.b rfl).pull (redι (clo z)) rfl) (((M.H R).pull _ _).pull _ _).isCInfNorm
  have hv (R : ℝ) : M.val R z 0 = 2 * a R := by
    have := GlobalTheory.T.flag_value_second_chern_degree HP HP.p4 HR _ _ M.q _ M.ar _ _ _ ((M.H R).pull M.b rfl) M.F (M.lam R) _ (redι (clo z)) hS _ (ha R)
    rwa [VdmWd.redι_clo] at this
  have w₁ : (redι (clo z) ≫ M.b) ≫ O.s.T.Z.s = redι (clo z) ≫ M.q := Category.assoc _ _ _
  have w₂ : (C.ρ ≫ redι (clo z) ≫ M.b) ≫ O.s.T.Z.s = C.ρ ≫ redι (clo z) ≫ M.q := by rw [Category.assoc, w₁]
  choose a' ha' using fun R => VMetric.exists_isCh2Deg HP.p4 _ _ _ (hcov _) C.reg.toIsArithVar _ _
    ((M.h R).pull _ w₂) ((M.H R).pull _ _).isCInfNorm
  have I₁ (R : ℝ) := (VMetric.isIsometry_pull_id_comp _ _ _ _ _ (M.h R)).2 _ _ _ _ M.b (redι (clo z)) rfl rfl w₁
  have I₂ (R : ℝ) := IsometryPullback.isIsometry_trans (IsometryPullback.isIsometry_pull (I₁ R) C.ρ rfl)
    ((VMetric.isIsometry_pull_id_comp _ _ _ _ _ (M.h R)).2 _ _ _ _ _ C.ρ w₁ rfl w₂)
  have e (R : ℝ) : a' R = C.deg * a R := CoverHodge.eq_deg_mul C (I₂ R) (ha R) (ha' R)
  have lim := tendsto_regSurf HP HH HR hr M.x _ w₂ C.reg (fun y => hbd _
    ((range_redι (clo z)).le ⟨C.ρ y, rfl⟩)) M.H M.dual ha'
  have hE := ((M.h 0).pull M.b rfl).isVB
  rw [← cxDeg_congr (((Scheme.Modules.pullback C.ρ).mapIso ((Scheme.Modules.pullbackComp (redι (clo z)) M.b).app _)) ≪≫
    (Scheme.Modules.pullbackComp C.ρ (redι (clo z) ≫ M.b)).app _)] at lim
  erw [CoverHodge.cxDeg_pull hS C (hE.pullback _), GlobalTheory.T.complex_degree_eq_determinant _ _ _ M.q _ hS _ _ hE] at lim
  have h0 : (C.deg : ℝ) ≠ 0 := Nat.cast_ne_zero.2 C.deg_pos.ne'
  have := lim.const_mul (2 / (C.deg : ℝ))
  convert this using 2
  · rw [hv, e]; field_simp
  · push_cast
    change r * (M.deg z 1 : ℝ) = 2 / C.deg * (r / 2 * (C.deg * (M.deg z 1 : ℝ)))
    field_simp
end GlobalTheory.SurfLimit
