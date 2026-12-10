-- Prove2me | solution 1 for GlobalTheory.Core.Deg.smallOn_univ_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:14:29.326363+00:00
-- url     : https://prove2.me/submissions/a16c3fcf-f069-4ac5-8a08-62473ee4fc12

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CollSBound
import Definitions.hex_94.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopEvaluationThresholdZero
import Definitions.hex_bc.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DegenerateConstant
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DiscreteSeriesDegreeBound
import Definitions.hex_e4.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyStatementOfAbsAndVandermonde
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_86.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelPrimeSplitsCompletelyInCmField
import Definitions.hex_07.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinprodPlacesOverTypePrimesSplit
import Definitions.hex_67.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIndicesColumnRowLevelsExact
import Definitions.hex_a7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StdLatIsOrthoLatticeAndMassProperties
import Definitions.hex_03.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdSubEqProdFactorial
import Definitions.hex_ce.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowHCParameterIsHCParamAndFormalDegreePos
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFdegSmulOfIsDS
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiscreteSeriesFormalDegreeProduct
import Definitions.hex_75.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRatioStatement
import Definitions.hex_59.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsRawMassAndGenusMass
import Definitions.hex_cd.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ElementarySizeBoundsOfSizeHypotheses
import Definitions.hex_df.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsThresholdCriticalLevelLowerBoundStatement
import Definitions.hex_4f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowColumnShapeOfWindowDataWidthGeOne
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedFormalDegreeEqVandermondeOfSizesStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallOnUnivUnconditional
import Theorems.hex_3d.hex_df.Thm_GlobalTheory_Core_Deg_AtRecord_isHCParam_uS
import Theorems.hex_26.hex_d0.Thm_GlobalTheory_Core_Deg_AtRecord_ratio_ranks
import Theorems.hex_6a.hex_04.Thm_GlobalTheory_Core_Deg_AtRecord_err_le
import Theorems.hex_ba.hex_18.Thm_GlobalTheory_Core_Deg_AtRecord_form_of_ranks
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3b.hex_65.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_t1
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_3c.hex_7b.Thm_Formalism_L2_SG_Pf_Tau_t2
import Theorems.hex_32.hex_b2.Thm_Formalism_MainNotions_tprod_mono
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_4b.hex_aa.Thm_GlobalTheory_Core_Deg_elementary_size_bounds_of_size_hypotheses
import Theorems.hex_01.hex_e1.Thm_GlobalTheory_Core_Deg_rowColumnShape_of_windowData_width_ge_one
import Theorems.hex_15.hex_d3.Thm_GlobalTheory_CritLevel_isHCParam_uS
import Theorems.hex_bb.hex_bf.Thm_GlobalTheory_CritLevel_ratio_ranks
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_IntTerm_Transp_trans
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_1b.hex_4d.Thm_GlobalTheory_LoopC_GlueCount_main
import Theorems.hex_2f.hex_50.Thm_GlobalTheory_LoopC_RowGlue_main
import Theorems.hex_79.hex_99.Thm_GlobalTheory_LoopC_RowSplit_main
import Theorems.hex_27.hex_3d.Thm_GlobalTheory_LoopC_RowsGenus_main
import Theorems.hex_6b.hex_3e.Thm_GlobalTheory_MassAtRecord_massRatio_at_record
import Theorems.hex_5d.hex_8b.Thm_GlobalTheory_MassOrth_main
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_Mass_CyclicDisc_main
import Theorems.hex_06.hex_6a.Thm_GlobalTheory_Mass_CyclicGenus_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_43.hex_de.Thm_GlobalTheory_Mass_GenusOrb_main
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_Mass_Hyperplane_main
import Theorems.hex_05.hex_81.Thm_GlobalTheory_Mass_LocWitt_Rel_trans
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_Mass_LocWitt_main
import Theorems.hex_b9.hex_4a.Thm_GlobalTheory_Mass_MaxExists_main
import Theorems.hex_ae.hex_c2.Thm_GlobalTheory_Mass_MaxFormula_main
import Theorems.hex_d5.hex_1a.Thm_GlobalTheory_Mass_MaxGenus_main
import Theorems.hex_4a.hex_47.Thm_GlobalTheory_Mass_OrbMono_main
import Theorems.hex_13.hex_38.Thm_GlobalTheory_Mass_RowEx_main
import Theorems.hex_8d.hex_c6.Thm_GlobalTheory_Mass_RowPerpMass_main
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_8c.hex_1d.Thm_GlobalTheory_Mass_RowsRawMass_main
import Theorems.hex_9a.hex_e7.Thm_GlobalTheory_Mass_SplitOver_main
import Theorems.hex_a4.hex_3a.Thm_GlobalTheory_Mass_StdMass_main
import Theorems.hex_57.hex_b9.Thm_GlobalTheory_MaxLatDet_main
import Theorems.hex_c1.hex_1b.Thm_GlobalTheory_MaxLatExpo_main
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_MaxLatStruct_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_e1.hex_65.Thm_GlobalTheory_SublatCount_main
import Theorems.hex_7c.hex_a2.Thm_GlobalTheory_T_exists_threshold_criticalLevel_lower_bound
import Theorems.hex_a9.hex_95.Thm_GlobalTheory_T_normalizedFormalDegree_eq_vandermonde_of_sizes
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_d5.hex_ea.Thm_GlobalTheory_WeylDimU_weyl_dimension
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_10.hex_13.Thm_PI_CMT_main
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_8e.hex_64.Thm_PI_WeylForKWork_DimensionInduction_main
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_6e.hex_90.Thm_UpperTheory_Reformulated_B_ExistsCoprimeMulDvdPow_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf GlobalTheory.Core.Deg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField Finset
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Deg
namespace GlobalTheory.Core.Deg
theorem _root_.solution : SmallOn Set.univ := by
  intro Cg cb Cu cT CT δ hcb _ hδ
  obtain ⟨t1, h1⟩ := elementary_size_bounds_of_size_hypotheses (8 / Real.log (1 + δ))
  obtain ⟨t2, h2⟩ := GlobalTheory.T.exists_threshold_criticalLevel_lower_bound cb Cu hcb
  obtain ⟨t3, h3⟩ := GlobalTheory.T.normalizedFormalDegree_eq_vandermonde_of_sizes
  refine ⟨max (max t1 t2) t3, fun C0 _ C' Cl hC' hCl D large₂ hT hR => ?_⟩
  have hC1 : t1 ≤ C' := (le_max_left _ _).trans ((le_max_left _ _).trans hC')
  have hCl1 : t1 ≤ Cl := (le_max_left _ _).trans ((le_max_left _ _).trans hCl)
  have hCl2 : t2 ≤ Cl := (le_max_right _ _).trans ((le_max_left _ _).trans hCl)
  have hC3 : t3 ≤ C' := (le_max_right _ _).trans hC'
  have hCl3 : t3 ≤ Cl := (le_max_right _ _).trans hCl
  have hVV : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → ∀ τ, VV D τ = vand (lamSH D.R (D.hc τ)) := fun hH0 =>
    h3 D large₂ C' Cl Cg cb Cu cT CT hC3 hCl3 hT hH0.1 (rowColumnShape_of_windowData_width_ge_one D C0 hH0.2.2 hH0.2.1)
  refine ⟨?_, ?_, ?_, fun hH0 => h2 D large₂ C' Cl Cg cT CT C0 hCl2 (hVV hH0) hH0,
    fun hH0 u => AtRecord.form_of_ranks D hR u (GlobalTheory.Mass.RowsRawMass.main D u) hH0.2.1⟩
  · intro τ w H _ _ z π hπ
    obtain ⟨g, -, hg⟩ := hπ
    exact (GlobalTheory.WeylDimU.weyl_dimension _ _ (AtRecord.isHCParam_uS D w τ)).1 H _ hg
  · intro _ w τ
    exact (GlobalTheory.WeylDimU.weyl_dimension _ _ (AtRecord.isHCParam_uS D w τ)).2
  · intro hH0 w
    obtain ⟨-, -, -, hk, hrd, -⟩ := h1 D large₂ C' Cl Cg cb Cu cT CT hC1 hCl1 hH0.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hg0, -, hg1, -, -, -, -, hv, -⟩ := hH0.1
    have hkR : (5 : ℝ) ≤ D.R.k := by
      have := D.R.m_add_three_le_k
      have := D.R.two_le_m
      exact_mod_cast (by omega : 5 ≤ D.R.k)
    have hrdv : D.host.rdE = 2 * D.host.v := by unfold Host.v; ring
    have hb : 1 ≤ large₂.sc.b := by linarith
    have h4 : (4 : ℝ) ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 :=
      le_trans (by nlinarith) (le_self_pow₀ (by nlinarith) (by norm_num))
    have hg0' : 4 ≤ D.host.g 0 := by exact_mod_cast h4.trans hg0
    have hg1' : 4 ≤ D.host.g 1 := by exact_mod_cast h4.trans hg1
    exact tprod_mono D (AtRecord.ratio_ranks D (GlobalTheory.MassAtRecord.massRatio_at_record D) hR (by linarith)
      hg0' hg1') (AtRecord.err_le D hδ hk) w
end GlobalTheory.Core.Deg
