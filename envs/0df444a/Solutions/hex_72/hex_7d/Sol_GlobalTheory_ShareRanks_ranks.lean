-- Prove2me | solution 1 for GlobalTheory.ShareRanks.ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T06:51:02.3215+00:00
-- url     : https://prove2.me/submissions/09ea0378-8ea6-4e54-b3d1-8d24efe00826

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_b3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotallyRealDegreeAndChartDimensionEq
import Definitions.hex_f3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormIndependentTranslatesStatement
import Definitions.hex_94.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerRankCuspFormsDetWeightOneComponentStatement
import Definitions.hex_59.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroBoundedSectionShiftedWeightStatement
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIndependentBoundedSectionsShiftedWeightLeStatement
import Definitions.hex_7a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoBinomialRatioBoundsStatement
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainCuspFormRanksShiftedWeights
import Theorems.hex_f2.hex_f7.Thm_GlobalTheory_ShareRanks_compT
import Theorems.hex_17.hex_d7.Thm_GlobalTheory_ShareRanks_exists_pull_ne
import Theorems.hex_4c.hex_a8.Thm_GlobalTheory_ShareRanks_tr_one_mem
import Theorems.hex_f1.hex_69.Thm_GlobalTheory_ShareRanks_nd_comp
import Theorems.hex_0b.hex_18.Thm_GlobalTheory_ShareRanks_nzT
import Theorems.hex_33.hex_97.Thm_GlobalTheory_ShareRanks_upper_cusp
import Theorems.hex_09.hex_dd.Thm_GlobalTheory_ShareRanks_lower_cusp
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_62.hex_a9.Thm_Formalism_FG_InjVAux_HasOrd_sub
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_5c.hex_68.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_hdx
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_02.hex_bc.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_sub
import Theorems.hex_59.hex_dc.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_sub
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_e0.hex_b4.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_r2
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_9d.hex_a1.Thm_Formalism_MainNotions_LatticeVariant_AdmQ_sub
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_2d.hex_2c.Thm_Formalism_MainNotions_Pk_Closed_sub
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a3.hex_1d.Thm_GlobalTheory_AffineThickening_Lifts_sub
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_e6.hex_34.Thm_GlobalTheory_FlagGram_key
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_ee.hex_7b.Thm_GlobalTheory_HasLogGrowth_sub
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_KS_IsCob_sub
import Theorems.hex_7d.hex_8f.Thm_GlobalTheory_KS_Sym_Der_sub
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_12.hex_a8.Thm_GlobalTheory_ShareOn_even_sOf
import Theorems.hex_02.hex_27.Thm_GlobalTheory_ShareOn_le_sOf
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_de.hex_b2.Thm_GlobalTheory_T_exists_cuspForm_independent_translates
import Theorems.hex_a8.hex_fd.Thm_GlobalTheory_T_two_binomial_ratio_bounds
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_b2.hex_c2.Thm_GlobalTheory_TypeDatumRefactor_key
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_89.hex_57.Thm_PI_TermsAtPtFiniteW_IntE_sub
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_31.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_sub
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShareRanks
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.ShareRanks
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (U C : Type) [Group U] [Finite U]
    [Finite C] [MulAction U C] (M : TwoLevels E r U C), LevelHyp (sub M ⊥) → 0 < M.p0 → M.p0 < r →
    ∀ (ka : Wt M.Ψ r) (T : ℕ), ArchOn M ka T → sOf M ≤ T →
      Ranks M ka (sOf M) ((M.dimY : ℝ) * (M.dimY + 6) / T) 2 := by
  intro E _ _ _ r U C _ _ _ _ M hLev h0 h1 ka T hArch hsT
  classical
  obtain ⟨L, Fp, rfl, hg1, hg2, hg3, hg4, hA⟩ := hArch
  haveI : Fintype (⊥ : Subgroup U) := Fintype.ofFinite _
  obtain ⟨u0, hu0, hnz⟩ :=
    GlobalTheory.T.exists_cuspForm_independent_translates E r (⊥ : Subgroup U) C (sub M ⊥) hLev (sOf M) (even_sOf M) (le_sOf M)
  have hc : ∀ c, ∃ δ : ℕ, (2 ≤ M.dimY ∧ 11 * M.dimY ^ 2 ≤ T) ∧
      UpC (M.comp c).toData (M.comp_Ψ c) M.Gm M.p0 (Fp + T • L)
        (δ * (T + 2 * M.dimY + 6).choose M.dimY) ∧
      UpC (M.comp c).toData (M.comp_Ψ c) M.Gm M.p0 (Fp + T • L - deMul M.Ψ r M.p0 (sOf M))
        (δ * (T + 2 * M.dimY + 6).choose M.dimY) ∧
      UpC (M.comp c).toData (M.comp_Ψ c) M.Gm M.p0 (Fp + T • L + 2 • deMul M.Ψ r M.p0 (sOf M))
        (δ * (T + 3 * M.dimY + 10).choose M.dimY) ∧
      LowC (M.comp c).toData (M.comp_Ψ c) M.Gm M.p0 (Fp + T • L - deMul M.Ψ r M.p0 (sOf M))
        (δ * (T + M.dimY).choose M.dimY) := by
    intro c
    have hnd := nd_comp M c
    have hg3' := hg3
    have hg4' := hg4
    rw [← hnd] at hg3' hg4'
    obtain ⟨x, hx, hdx⟩ := hnz c
    obtain ⟨h, hh⟩ := exists_pull_ne (sub M ⊥) hdx
    have hh1 : (h : U) = 1 := Subgroup.mem_bot.1 h.2
    change u0 ((h : U) • c) (lact (M.tr (h : U) c) x) ≠ 0 at hh
    rw [hh1, one_smul] at hh
    have hγ := tr_one_mem M c
    obtain ⟨y, hy, hy0⟩ := nzT (M.comp c).toData (M.comp_Ψ c) M.Gm M.p0 (M.comp_Gm c) (M.comp_basePoint c) (u0 c)
      (hu0 c).1.1 hγ (M.χ_one c _ _ hγ) x hx hh
    obtain ⟨δ, hn, c1, c2, c3, c4⟩ := compT (M.comp c) (M.comp_Ψ c) M.Gm M.p0 (M.comp_Gm c) (M.comp_basePoint c) L Fp T
      (sOf M) (hA c) h0 h1 hg1 hg2 hg3' hg4' (even_sOf M) hsT (u0 c) (hu0 c) ⟨y, hy, hy0⟩
    rw [hnd] at hn c1 c2 c3 c4
    exact ⟨δ, hn, c1, c2, c3, c4⟩
  choose δ hn c1 c2 c3 c4 using hc
  obtain ⟨f0, r0⟩ := upper_cusp M _ _ c1
  obtain ⟨fm, -⟩ := upper_cusp M _ _ c2
  obtain ⟨f2, r2⟩ := upper_cusp M _ _ c3
  have l0 := lower_cusp M _ _ c4
  haveI : Fintype C := Fintype.ofFinite C
  rw [finsum_eq_sum_of_fintype] at r0 r2 l0
  set n := M.dimY with hn_def
  have hb : ∀ c, (T + 3 * n + 10).choose n ≤ 2 * (T + n).choose n ∧
      (1 - (n : ℝ) * (n + 6) / T) * ((T + 2 * n + 6).choose n : ℕ) ≤ ((T + n).choose n : ℕ) :=
    fun c => GlobalTheory.T.two_binomial_ratio_bounds T n (hn c).1 (hn c).2
  refine ⟨f0, f2, ?_, ?_, fm⟩
  · by_cases hε : 1 - (n : ℝ) * (n + 6) / T ≤ 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hε (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · push_neg at hε
      have r0' : (finrank ℂ (M.cusp (Fp + T • L)) : ℝ) ≤ ∑ c, (δ c : ℝ) * ((T + 2 * n + 6).choose n : ℕ) := by
        exact_mod_cast r0
      have l0' : ∑ c, (δ c : ℝ) * ((T + n).choose n : ℕ) ≤
          (finrank ℂ (M.cusp (Fp + T • L - deMul M.Ψ r M.p0 (sOf M))) : ℝ) := by
        exact_mod_cast l0
      calc (1 - (n : ℝ) * (n + 6) / T) * finrank ℂ (M.cusp (Fp + T • L))
          ≤ (1 - (n : ℝ) * (n + 6) / T) * ∑ c, (δ c : ℝ) * ((T + 2 * n + 6).choose n : ℕ) :=
            mul_le_mul_of_nonneg_left r0' hε.le
        _ = ∑ c, (δ c : ℝ) * ((1 - (n : ℝ) * (n + 6) / T) * ((T + 2 * n + 6).choose n : ℕ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            ring
        _ ≤ ∑ c, (δ c : ℝ) * ((T + n).choose n : ℕ) :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hb c).2 (Nat.cast_nonneg _)
        _ ≤ _ := l0'
  · have key : finrank ℂ (M.cusp (Fp + T • L + 2 • deMul M.Ψ r M.p0 (sOf M))) ≤
        2 * finrank ℂ (M.cusp (Fp + T • L - deMul M.Ψ r M.p0 (sOf M))) := by
      calc _ ≤ ∑ c, δ c * (T + 3 * n + 10).choose n := r2
        _ ≤ ∑ c, δ c * (2 * (T + n).choose n) :=
            Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left _ (hb c).1
        _ = 2 * ∑ c, δ c * (T + n).choose n := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            ring
        _ ≤ _ := Nat.mul_le_mul_left _ l0
    exact_mod_cast key
end GlobalTheory.ShareRanks
