-- Prove2me | solution 1 for GlobalTheory.TopFlip.exists_twistElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:50:53.036739+00:00
-- url     : https://prove2.me/submissions/9ab8c9bb-145b-4c03-ac14-aa1aceb4293a

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_d2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfPowEqOne
import Definitions.hex_9e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoreChainAdjointLatticeExchange
import Definitions.hex_1c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarisationTwistLatticeSelfDualSameStabilisers
import Definitions.hex_f2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalSumSelfDualExists
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_50.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowLocalEqCompletedHomLattice
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_dc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteUnitarySelfDualLatticeGridDoubling
import Theorems.hex_d4.hex_b5.Thm_GlobalTheory_TopFlip_TwistElt_exists_twist
import Theorems.hex_e8.hex_95.Thm_GlobalTheory_TopFlip_TwistElt_idemSum_mul
import Theorems.hex_0f.hex_ca.Thm_GlobalTheory_TopFlip_TwistElt_smul_mem_latO
import Theorems.hex_32.hex_23.Thm_GlobalTheory_TopFlip_TwistElt_topR_stack
import Theorems.hex_56.hex_38.Thm_GlobalTheory_TopFlip_TwistElt_botR_stack
import Theorems.hex_dc.hex_51.Thm_GlobalTheory_TopFlip_TwistElt_rows_ext
import Theorems.hex_30.hex_78.Thm_GlobalTheory_TopFlip_TwistElt_mem_latO_sum
import Theorems.hex_eb.hex_e4.Thm_GlobalTheory_TopFlip_TwistElt_act_blk
import Theorems.hex_cd.hex_12.Thm_GlobalTheory_TopFlip_TwistElt_blk_mem_GfC
import Theorems.hex_27.hex_dc.Thm_GlobalTheory_TopFlip_TwistElt_smul_eq_of_half
import Theorems.hex_e7.hex_c6.Thm_GlobalTheory_TopFlip_TwistElt_adj_mem_iff
import Theorems.hex_56.hex_39.Thm_GlobalTheory_TopFlip_TwistElt_adjM_negSp
import Theorems.hex_4d.hex_ac.Thm_GlobalTheory_TopFlip_TwistElt_latO_neg
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_62.hex_78.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_neg
import Theorems.hex_6d.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_neg
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_a4.hex_57.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_scal
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_b1.hex_49.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_neg
import Theorems.hex_b2.hex_97.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_neg
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_27.hex_8f.Thm_Formalism_IndefR_Fin_cA_cA
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_29.hex_d7.Thm_Formalism_L2_Col_inv_smul_mem
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_b8.hex_08.Thm_Formalism_L2_Ker_TorS_neg
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_85.hex_77.Thm_Formalism_MainNotions_G_Joints_HomD_neg
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_0b.hex_ec.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_neg
import Theorems.hex_8e.hex_57.Thm_Formalism_NG_IdemLiftAlt_mul_mem_left
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_57.hex_e5.Thm_GlobalTheory_FinPl_SplitApprox_cA_cA
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_92.hex_fd.Thm_GlobalTheory_FunObj_node_isV
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_72.hex_35.Thm_GlobalTheory_GeoActCompare_cast_mul
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ
import Theorems.hex_0c.hex_6a.Thm_GlobalTheory_GlEmbed_scal
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_be.hex_e7.Thm_GlobalTheory_HasLogGrowth_neg
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_df.hex_c2.Thm_GlobalTheory_IwahoriInj_Deep_neg
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_6e.hex_b5.Thm_GlobalTheory_LatExchPf_b_mul_c
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_90.hex_2d.Thm_GlobalTheory_LevelSquare_exists_twist
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_MovedIdem_cA_cA
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_9d.hex_7b.Thm_GlobalTheory_RowLoc_mem_latO_negSp
import Theorems.hex_f9.hex_e3.Thm_GlobalTheory_ScaleSelfDual_inv_smul_mem
import Theorems.hex_96.hex_43.Thm_GlobalTheory_ScaleSelfDual_scaleLat_twist_selfDual
import Theorems.hex_c7.hex_5b.Thm_GlobalTheory_ScaleSelfDual_smul_mem_scaleLat
import Theorems.hex_ff.hex_7e.Thm_GlobalTheory_ScaleSelfDual_twist_ne_zero
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_2f.hex_52.Thm_GlobalTheory_SeeSaw_cA_cA
import Theorems.hex_61.hex_2b.Thm_GlobalTheory_SelfDualAt_smul_mem_latO
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c2.hex_f9.Thm_GlobalTheory_SourceUnip_scal
import Theorems.hex_ee.hex_6d.Thm_GlobalTheory_SplitCentral_cA_cA
import Theorems.hex_d7.hex_71.Thm_GlobalTheory_SplitDualLat_cA_cA
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_Twist_OrthSum_selfDual_hsum
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2f.hex_0c.Thm_GlobalTheory_VacInert_cA_cA
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_10.hex_e6.Thm_PI_QnCovHatW_scal
import Theorems.hex_d0.hex_e6.Thm_PI_TermsAtPtFiniteW_IntE_neg
import Theorems.hex_3e.hex_11.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_scal
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopFlip
open scoped nonZeroDivisors
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory.TopFlip.TwistElt GlobalTheory.LatExchPf GlobalTheory.RouteSeesaw
namespace GlobalTheory.TopFlip
theorem _root_.solution : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData L sc} {μ₀ : T}, L.Is μ₀ → ∀ i j : Fin D.R.m, ∃ h ∈ GfC (spX G i j), ∃ Λ : Submodule (𝓞 D.host.E) (Fin (spX G i j).rank → D.host.E),
      IsSelfDualC (spX G i j) Λ ∧
      (∀ t, SquareStanding G t → ∀ ε, IsIdemSum ε (locPl G t) → ∀ (S : HSp D) (x : WO S (spX G i j)),
        IsHalf ε x ∨ IsHalf (cA D ε) x → actO S (spX G i j) 1 h x = x) ∧
      (∀ (S : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)), IsSelfDualC S ΛS → ∀ u : WO S (spX G i j),
        u ∈ latO S (spX G i j) ΛS Λ (fun _ => True) ↔
          ∃ u₀ ∈ latO S (spX G i j) ΛS (latX G i j) (fun _ => True), u = actO S (spX G i j) 1 h u₀) ∧
      (latO (GlobalTheory.Grid.neg (spW G i j)) (spX G i j) (G.Λ (.grid (i + 1) (j + 1))) Λ (fun _ => True) : Set _) = orderingsOnSpW G i j ∧
      (latO (spW₁ G i j) (spX G i j) (G.Λ (.grid i j)) Λ (fun _ => True) : Set _) = orderingsOnSpWOne G i j := by
  intro D T L sc G μ₀ hL i j
  obtain ⟨U, hU, hinf, c1, c2, hloc⟩ := exists_twist D
  have hV : IsSelfDualC (spV G i j) (G.Λ (.grid i (j + 1))) := (node_isV G hL (X := .grid i (j + 1)) ⟨i.2.le, j.2⟩).sd
  have hV₁ : IsSelfDualC (spV₁ G i j) (G.Λ (.grid (i + 1) j)) := (node_isV G hL (X := .grid (i + 1) j) ⟨i.2, j.2.le⟩).sd
  have hb : (D.host.AAbar * D.host.AA⁻¹) ^ (0 + 1) = D.host.AAbar * D.host.AA⁻¹ := pow_one _
  have hbi : ((D.host.AAbar * D.host.AA⁻¹) ^ (0 + 1))⁻¹ = D.host.AA * D.host.AAbar⁻¹ := by
    rw [hb, mul_inv, inv_inv, mul_comm]
  refine ⟨blk _ _ (1, scal _ U hU), blk_mem_GfC hU hinf, GlobalTheory.Doubling.sumLat finSumFinEquiv (G.Λ (.grid i (j + 1)))
    (GlobalTheory.CoreOnto.scaleLat ((D.host.AAbar * D.host.AA⁻¹) ^ (0 + 1)) (G.Λ (.grid (i + 1) j))),
    GlobalTheory.Twist.OrthSum.selfDual_hsum hV (GlobalTheory.ScaleSelfDual.scaleLat_twist_selfDual D _ _ hV₁ _).1,
    fun t ht ε hε S x hx => ?_, fun S ΛS _ u => ?_, ?_, ?_⟩
  · have h1 : ε * U = ε := idemSum_mul hε fun Q hQ => hloc Q fun h => ht.2 Q hQ (by
      rw [show D.host.QS * D.host.q * D.host.d * Ideal.absNorm D.host.ccK = D.host.d * GlobalTheory.HalfCompare.badInt D by ring, Nat.cast_mul]
      exact Ideal.mul_mem_left _ _ h)
    have h2 : cA D ε * U = cA D ε := by
      have h3 : ε * cA D U = ε := by rw [← h1, mul_assoc, hU, mul_one, h1]
      have h4 := congrArg (cA D) h3
      rwa [RingHom.map_mul, GlobalTheory.DualPairCheck.cA_cA] at h4
    have h5 : U • botR x = botR x := by
      rcases hx with hx | hx
      · exact smul_eq_of_half h1 fun a b => hx _ b
      · exact smul_eq_of_half h2 fun a b => hx _ b
    rw [act_blk, h5]
    exact rows_ext (topR_stack _ _) (botR_stack _ _)
  · rw [mem_latO_sum]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨stack (topR u) (cA D U • botR u), mem_latO_sum.2 ?_, ?_⟩
      · rw [topR_stack, botR_stack]
        exact ⟨h1, smul_mem_latO ((mul_comm _ _).trans b_mul_c) c2 (fun d hd t ht =>
          GlobalTheory.ScaleSelfDual.inv_smul_mem (GlobalTheory.ScaleSelfDual.twist_ne_zero D _) (hbi ▸ hd) ht) h2⟩
      · rw [act_blk, topR_stack, botR_stack, smul_smul, hU, one_smul]
        exact (rows_ext (topR_stack _ _) (botR_stack _ _)).symm
    · rintro ⟨u₀, h0, rfl⟩
      obtain ⟨h1, h2⟩ := mem_latO_sum.1 h0
      rw [act_blk, topR_stack, botR_stack]
      exact ⟨h1, smul_mem_latO b_mul_c c1 (fun d hd t ht => GlobalTheory.ScaleSelfDual.smul_mem_scaleLat (hb.symm ▸ hd) ht) h2⟩
  · ext x
    refine mem_latO_sum.trans (and_congr ?_ ?_)
    · rw [latO_neg]
    · rw [latO_neg]
      exact GlobalTheory.RowLoc.mem_latO_negSp.trans (adj_mem_iff _)
  · ext x
    refine mem_latO_sum.trans (and_congr Iff.rfl ((adj_mem_iff _).trans ?_))
    rw [adjM_negSp]
    exact (neg_mem_iff.trans GlobalTheory.RowLoc.mem_latO_negSp).symm
end GlobalTheory.TopFlip
