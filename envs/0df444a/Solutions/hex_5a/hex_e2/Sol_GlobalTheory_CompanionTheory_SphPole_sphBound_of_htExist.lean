-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphPole.sphBound_of_htExist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:52:53.763825+00:00
-- url     : https://prove2.me/submissions/2ef39231-d0f2-4d8d-9c16-b9d46ef5aeb7

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_54.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GodementSummableHeightRpowRepresentativesStatement
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Definitions.hex_af.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemDoublingSiegelParabolicIffChartMemSiegelUnnStatement
import Definitions.hex_17.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryChartSiegelLeviDetEqStatement
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledSpaceMaximalLevelLatticeStatement
import Definitions.hex_a1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactLevelHeightScalesIsotropicFrameStatement
import Definitions.hex_de.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameRankLeAndExistsRationalSwapStatement
import Definitions.hex_9f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureHeightShellLeIsotropicFrameQuotientStatement
import Definitions.hex_a0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicEisensteinSeriesRationalPointsPermuteTeStatement
import Definitions.hex_fd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLintegralRpowLeOfShellBoundStatement
import Definitions.hex_08.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetLIntegralTsumUnfoldOfCosetRepresentativesStatement
import Definitions.hex_90.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__LeftInvOfIsSection_df7d465536a8a8e8
import Definitions.hex_d2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledSpaceMaximalLevelLattice
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Definitions.hex_71.hex_d2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelSectionLeviMulEqAbsDetPow_457a9cbf5f122710
import Definitions.hex_10.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittDecompositionIsotropicFrameEisensteinDictionStatement
import Definitions.hex_55.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerInductionLaw
import Definitions.hex_8b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledBasisSkewColumnMatrixGramInverseStatement
import Definitions.hex_f9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSiegelParabolicConjDoubledCompact
import Definitions.hex_6c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalBoundOfHeights
import Theorems.hex_d0.hex_5c.Thm_GlobalTheory_CompanionTheory_SphPole_height_bound
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_91.hex_52.Thm_GlobalTheory_BesselChar_StrictUp_mul_left
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_64.hex_e8.Thm_GlobalTheory_CompleteHomogeneousBound_WeightedSummable_mul
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_Cont_HolValueAt_div
import Theorems.hex_96.hex_21.Thm_GlobalTheory_Cont_IsExtAt_div
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_26.hex_42.Thm_GlobalTheory_DivDual_Dv_mul
import Theorems.hex_6c.hex_1d.Thm_GlobalTheory_DoubleCosetComm_InDC_mul
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_6e.hex_c9.Thm_GlobalTheory_Eis_Conv_Bdd_mul
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_20.hex_fe.Thm_GlobalTheory_GaugeEx_HermMod_Scales_mul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_47.hex_53.Thm_GlobalTheory_MeanDual_Carries_mul
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_OddRank_Ex_mul
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_a0.hex_3c.Thm_GlobalTheory_OrbitTerm_FixesFirst_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_Phase_IsMu_mul
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_Phase_Ph_mul
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_RatAut_IsRat_mul
import Theorems.hex_c8.hex_8c.Thm_GlobalTheory_RatAut_IsScalar_mul
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b4.hex_fa.Thm_GlobalTheory_SplitFlip_CondLE_div
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_db.hex_a9.Thm_GlobalTheory_SplitHecke_Hk_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_39.hex_45.Thm_GlobalTheory_StepLaw_ResAt_mul
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_StepLaw_UnrOff_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_UnRep_FullReps_Bd_mul
import Theorems.hex_06.hex_8b.Thm_GlobalTheory_UnipCocptForm_key
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_VacuumScalar_UnitAt_mul
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_e2.hex_fc.Thm_GlobalTheory_WeylGL_IntM_mul
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal TensorProduct Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphPole
namespace GlobalTheory.CompanionTheory.SphPole
theorem _root_.solution : HtExist → SphBound := by
  intro hE D p hp H hH C hC
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  obtain ⟨H', hH', B, hB⟩ := height_bound D r
  obtain ⟨-, C₀, hC₀, hcov⟩ := hE D (r + 1)
  have hHc : Continuous fun g : G D (r + 1) => (H g : ℝ) := NNReal.continuous_coe.comp hH.1
  have hHc' : Continuous fun g : G D (r + 1) => (H' g : ℝ) := NNReal.continuous_coe.comp hH'.1
  have hpos' : ∀ g, (0 : ℝ) < H' g := fun g => NNReal.coe_pos.2 (hH'.2.1 g)
  have hcont : Continuous (fun u : G D (r + 1) × G D (r + 1) => (H (u.1 * u.2) : ℝ) / (H' u.1 : ℝ)) :=
    (hHc.comp (continuous_fst.mul continuous_snd)).div (hHc'.comp continuous_fst) fun u => (hpos' _).ne'
  obtain ⟨c, hc⟩ := (hC₀.prod hC).exists_bound_of_continuousOn hcont.continuousOn
  set c₁ : ℝ := max c 1 with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  have hc₁0 : 0 < c₁ := by linarith
  have key : ∀ γ : G D (r + 1), ∀ h ∈ C, (H (γ * h) : ℝ) ≤ c₁ * H' γ := by
    intro γ h hh
    obtain ⟨q, hq, c₀, hc₀, rfl⟩ := hcov γ
    let a := HeightExists.leviBlock (D := D) (n := r + 1) ⟨q, hq⟩
    have e1 : H (q * c₀ * h) = absA D (Matrix.GeneralLinearGroup.det a) * H (c₀ * h) := by
      rw [mul_assoc]; exact hH.2.2 q hq a rfl _
    have e2 : H' (q * c₀) = absA D (Matrix.GeneralLinearGroup.det a) * H' c₀ := hH'.2.2 q hq a rfl _
    have h3 : (H (c₀ * h) : ℝ) ≤ c₁ * H' c₀ := by
      have := hc (c₀, h) ⟨hc₀, hh⟩
      have h4 : (H (c₀ * h) : ℝ) / H' c₀ ≤ c₁ := ((le_abs_self _).trans this).trans (le_max_left _ _)
      exact (div_le_iff₀ (hpos' _)).1 h4
    rw [e1, e2]
    push_cast
    have : (0 : ℝ) ≤ absA D (Matrix.GeneralLinearGroup.det a) := NNReal.coe_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h3 this]
  set c₂ : ℝ := c₁ ^ (((r + 1 : ℕ) : ℝ) + 1) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  refine ⟨c₂ * B, fun σ hσ h hh => ?_⟩
  obtain ⟨hσ1, hσ2⟩ := hσ
  set ε : ℝ := σ - ((r + 1 : ℕ) : ℝ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 := by rw [hε]; linarith
  have hx : σ + ((r + 1 : ℕ) : ℝ) / 2 = ((r + 1 : ℕ) : ℝ) + ε := by rw [hε]; ring
  rw [hx]
  obtain ⟨hS, hle⟩ := hB ε hε0 hε1
  have hterm : ∀ q : GlobalTheory.Eis.Cosets (P D (r + 1)) (GF D (r + 1)),
      (H ((q.out : GF D (r + 1)) * h) : ℝ) ^ (((r + 1 : ℕ) : ℝ) + ε) ≤
        c₂ * (H' (q.out : GF D (r + 1)) : ℝ) ^ (((r + 1 : ℕ) : ℝ) + ε) := by
    intro q
    have hx0 : 0 ≤ ((r + 1 : ℕ) : ℝ) + ε := by positivity
    calc _ ≤ (c₁ * H' (q.out : GF D (r + 1))) ^ (((r + 1 : ℕ) : ℝ) + ε) :=
          Real.rpow_le_rpow (NNReal.coe_nonneg _) (key _ h hh) hx0
      _ = c₁ ^ (((r + 1 : ℕ) : ℝ) + ε) * (H' (q.out : GF D (r + 1)) : ℝ) ^ (((r + 1 : ℕ) : ℝ) + ε) :=
          Real.mul_rpow hc₁0.le (NNReal.coe_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hc₁1 (by linarith))
          (by positivity)
  have hS2 := hS.mul_left c₂
  have hs : Summable fun q : GlobalTheory.Eis.Cosets (P D (r + 1)) (GF D (r + 1)) =>
      (H ((q.out : GF D (r + 1)) * h) : ℝ) ^ (((r + 1 : ℕ) : ℝ) + ε) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm hS2
  refine ⟨hs, ?_⟩
  calc _ ≤ ε * ∑' q : GlobalTheory.Eis.Cosets (P D (r + 1)) (GF D (r + 1)),
        c₂ * (H' (q.out : GF D (r + 1)) : ℝ) ^ (((r + 1 : ℕ) : ℝ) + ε) :=
        mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hterm hS2) hε0.le
    _ = c₂ * (ε * ∑' q : GlobalTheory.Eis.Cosets (P D (r + 1)) (GF D (r + 1)),
        (H' (q.out : GF D (r + 1)) : ℝ) ^ (((r + 1 : ℕ) : ℝ) + ε)) := by
        rw [tsum_mul_left]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hc₂0
end GlobalTheory.CompanionTheory.SphPole
