-- Prove2me | solution 1 for UpperTheory.HeckeLevelFrameExistence.frameEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T01:58:39.253392+00:00
-- url     : https://prove2.me/submissions/b7e7a124-b447-44e6-ae11-99c242f6a49f

import Definitions.hex_6f.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_HeckeEigenvalueFiniteness_PowEigAlt
import Definitions.hex_ce.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_CompFixSAlt
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedVectorGivesLocalComponentSphericalVectStatement
import Definitions.hex_21.hex_81.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_HeckeEigenvalueFiniteness_KUEqKLOfNotMemBad
import Theorems.hex_b3.hex_2d.Thm_UpperTheory_HeckeLevelFrameExistence_levOff
import Theorems.hex_b9.hex_94.Thm_UpperTheory_HeckeLevelFrameExistence_hasLevel
import Theorems.hex_e7.hex_6a.Thm_UpperTheory_HeckeLevelFrameExistence_loc_ok
import Theorems.hex_4e.hex_8c.Thm_UpperTheory_HeckeLevelFrameExistence_loc_mok
import Theorems.hex_f5.hex_6c.Thm_UpperTheory_HeckeLevelFrameExistence_eig_B
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_b8.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_T_ne
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_c6.hex_2a.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_T_ne
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_7c.hex_32.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_cw
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_21.hex_be.Thm_GlobalTheory_CapelliCoef_IsCoef_smooth
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_97.hex_0e.Thm_GlobalTheory_FinWeil_IsHeis_swap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_JR_WeilProd_TensorTest_map_zero
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f8.hex_b8.Thm_GlobalTheory_Mem_Lift_IsKerSys_swap
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c4.hex_21.Thm_GlobalTheory_SignedHC_HePair_swap
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ed.hex_ff.Thm_GlobalTheory_T_unramifiedVector_gives_localComponent_sphericalVector
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_UnitLemma_Desc_FieldIdem_map
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_0e.hex_ba.Thm_P2M_GlobalTheory_Grow_ModGrowth__swap_882dfb18aec7
import Theorems.hex_d0.hex_eb.Thm_PI_PolynomialProperness_TauN_T_ne
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_3e.hex_bd.Thm_PositivityTheory_Rg_BcB_F_U_uFam_of
import Theorems.hex_a6.hex_41.Thm_PositivityTheory_Rg_BcB_F_U_uMod_of
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.FX
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.HeckeLevelFrameExistence
set_option maxHeartbeats 1000000
namespace UpperTheory.HeckeLevelFrameExistence
theorem _root_.solution (hUS : USide) (hSph : SphOne) (hSpec : SpecTrace) (hA : LocAlg) (hTb : ExTb) (hSat : Inert.SatEx)
    (hUnif : Inert.UnifOf) (hCE : ConeEig) (hSC : SatCompAt) (hCI : CandIndep) (hCF : CandFin) (hM0 : FrameBoundModuleCondition)
    (hCone : ConeTwo) (hG : GcHecke) (hC : LocC) (hLE : LocE) (hMu : MuVal) (hP : PowEig) : FrameEx := by
  intro hR E _ _ _ hE n hn π hπ S F₀ T
  obtain ⟨T', b, hne, hT', -, hTle⟩ := hTb hR E hE n hn π hπ S F₀ T
  have hL : ∀ c e, U.LevelOff F₀.Sec (F₀.loc T' c e b).B (F₀.loc T' c e b).KU := fun c e =>
    levOff F₀ T' c e b fun w hw => ⟨(hT' w hw).1, (hT' w hw).2.2.2.1⟩
  obtain ⟨fam⟩ := U.uFam_of hUS hE hn F₀.hSec F₀.lam (hL 0 0).2.1
  obtain ⟨i₀, hi₀⟩ := fam.all π hπ F₀.hlam
    (hasLevel F₀ T' 0 0 b fun w hw => ⟨(hT' w hw).2.2.2.1, (hT' w hw).2.2.2.2⟩)
  obtain ⟨hZ, hD, m₀, hm₀⟩ := hCF hR E hE n hn π hπ S F₀ T' 0 0 b fun w hw => ⟨(hT' w hw).2.1, (hT' w hw).2.2.2.2⟩
  choose Z hZf hZ using hZ

  have hT : ∀ w, ∃ cw : (Fin n → ℤ) →₀ ℂ, w ∈ T' → (↑cw.support : Set (Fin n → ℤ)) ⊆ coneGL n 2 ∧
      (∃ y : fixed (fam.σ i₀ w).ρ (iwU n w (b w)), y ≠ 0 ∧
        locOp (fam.σ i₀ w) (iwU n w (b w)) (gc w (b w) (F₀.d₀.ϖ w) cw) y = y) ∧
      ∀ i s (h : LocData.admitted n (F₀.C.a i) s) ξa ξb, (ξa, ξb) ∈ Z i w →
        (cw.sum fun x t => t * (-qh w) ^ (-vRes n (F₀.C.a i) (lOf x) s) * ev2 w ξa ξb (restr x _ h.2.1) (restr x _ h.2.2)) ≠ 0 →
        PositivityTheory.Rg.BcB.N3.Mono ξa ∧ PositivityTheory.Rg.BcB.N3.Mono ξb ∧ ∀ (ϖ : w.adicCompletion E) (q : ℕ), IsUnramInv ϖ (cj w) q →
          ∀ α, HasSatAt π w (cj w) ϖ q α →
            (Finset.univ.val.map ξa).map (· * (F₀.μ ^ (n - F₀.C.a i)).val w) +
              (Finset.univ.val.map ξb).map (· * (F₀.μ ^ F₀.C.a i).val w) = GlobalTheory.LGrp.bcParam n α := by
    intro w
    by_cases hw : w ∈ T'
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    obtain ⟨hsec, hs, hu, hb, -⟩ := hT' w hw
    obtain ⟨q', hq'⟩ := hUnif E hE w hs _ (F₀.unif w).1
    have hadm : IsAdmissible (fam.σ i₀ w).ρ :=
      ⟨(fam.σ i₀ w).smooth, fun K hK _ => ((fam.comp i₀).2.2.2 w hsec).2.2 K hK⟩
    obtain ⟨α', hα'⟩ := hSat E n w hs (b w) _ q' hb (F₀.unif w).1 hq' _ hadm (GlobalTheory.T.unramifiedVector_gives_localComponent_sphericalVector E hE n π hπ w _ (hi₀ w hsec) hu)
    obtain ⟨ξ, hξm, hξ, y, hy0, hy⟩ := hCE E n w hs (b w) _ q' _ α' hb (F₀.unif w).1 hq' hadm hα'
    obtain ⟨cw, h1, h2, h3⟩ := hC E n w F₀.C.ι F₀.C.a (fun i => Z i w) ξ F₀.C.le (fun i => hZf i w) hξm
    refine ⟨cw, fun _ => ⟨h1, ⟨y, hy0, by rw [hy cw h1, h2, one_smul]⟩, fun i s h ξa ξb hz h0 => ?_⟩⟩
    obtain ⟨a1, a2, a3⟩ := h3 i s h ξa ξb hz h0
    refine ⟨a1, a2, fun ϖ q hq α hα => ?_⟩
    have hϖ : ϖ ≠ 0 := by
      rintro rfl
      have := hq.2.2.2.1
      rw [map_zero] at this
      exact WithZero.coe_ne_zero this.symm
    rw [hMu E _ _ F₀.hμ w hs, hMu E _ _ F₀.hμ w hs, a3, hξ]
    exact (hSC E n π hπ w hs _ (b w) (Units.mk0 ϖ hϖ) _ q q' α α' (hi₀ w hsec) hb (F₀.unif w).1 hq hq' hα hα').symm
  choose c hc using hT

  have hS : ∀ w, ∃ (ew : GLw n w → ℂ) (mw : ℕ), w ∈ F₀.d₀.S₀ → IsHk (F₀.d₀.K' w) ew ∧
      (IsHecke ((F₀.d₀.K' w).subgroupOf (UL n w)) (fun y => ew y.1) ∧
        ∃ y : fixed (fam.σ i₀ w).ρ ((F₀.d₀.K' w).subgroupOf (UL n w)), y ≠ 0 ∧
          locOp (fam.σ i₀ w) ((F₀.d₀.K' w).subgroupOf (UL n w)) (fun y => ew y.1) y = y) ∧
      (∃ P : SmIrr (GLw n w), IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) P.ρ ∧
        ∀ i s₁ s₂ Pa Pb D, F₀.Cand (F₀.loc T' 0 0 b) i s₁ s₂ Pa Pb D → ∀ τ : SmIrr (GLw n w),
          GlobalTheory.SmGL.IsSubquotient τ.ρ (prodAt D w) → IsEmpty (τ.ρ.Equiv P.ρ) →
            ∀ y ∈ fixed τ.ρ (F₀.d₀.K' w), hk τ.ρ (F₀.d₀.K' w) ew y = 0) ∧
      ∀ i s₁ s₂ Pa Pb D, F₀.Cand (F₀.loc T' 0 0 b) i s₁ s₂ Pa Pb D →
        Module.finrank ℂ ↥(fixed (prodAt D w) (F₀.d₀.K' w)) < mw := by
    intro w
    by_cases hw : w ∈ F₀.d₀.S₀
    swap
    · exact ⟨0, 0, fun h => absurd h hw⟩
    obtain ⟨k, Dl, hDl⟩ := hD w hw
    have hwT : w ∉ T' := fun h => (hT' w h).2.2.2.2.1 hw
    have hK : (F₀.loc T' 0 0 b).KU w = (F₀.d₀.K' w).subgroupOf (UL n w) := (if_neg hwT).trans (if_pos hw)
    have hfix := ((fam.comp i₀).2.2.2 w (F₀.S₀ w hw).1).2.1
    rw [hK] at hfix
    obtain ⟨ew, P, h1, h2, h3, h4, h5⟩ := hLE E n w (F₀.S₀ w hw).2 _ (F₀.ok₀.K' w hw).1 (F₀.ok₀.K' w hw).2.1 (F₀.K'_lev w hw)
      _ hfix k Dl
    refine ⟨ew, (Finset.univ.sup fun j => Module.finrank ℂ ↥(fixed (prodAt (Dl j) w) (F₀.d₀.K' w))) + 1, fun _ =>
      ⟨h1, ⟨h2, h4⟩, ⟨P, h3 π (hi₀ w (F₀.S₀ w hw).1), fun i s₁ s₂ Pa Pb D hcand τ hτ => ?_⟩, fun i s₁ s₂ Pa Pb D hcand => ?_⟩⟩
    · obtain ⟨j, hj, -⟩ := hDl i s₁ s₂ Pa Pb D hcand
      exact h5 j τ ((hj τ).1 hτ)
    · obtain ⟨j, -, hj, -⟩ := hDl i s₁ s₂ Pa Pb D hcand
      rw [hj]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j => Module.finrank ℂ ↥(fixed (prodAt (Dl j) w) (F₀.d₀.K' w)))
        (Finset.mem_univ j))
  choose e mS he using hS
  have hcand : ∀ {i s₁ s₂ Pa Pb D}, F₀.Cand (F₀.loc T' c e b) i s₁ s₂ Pa Pb D → F₀.Cand (F₀.loc T' 0 0 b) i s₁ s₂ Pa Pb D :=
    fun h => (hCI hR E n π S F₀ T' c 0 e 0 b b _ _ _ _ _ _).1 h
  let m : ℕ := m₀ + F₀.d₀.S₀.sup mS + 1
  let fam' : U.UFam F₀.Sec F₀.lam (F₀.loc T' c e b).KU := fam
  obtain ⟨R⟩ := U.uMod_of hSph hSpec hE fam' (hL c e) ((F₀.loc T' c e b).gU m)
  obtain ⟨v, hv0, hv1, hv2⟩ := R.eig i₀ (eig_B F₀ T' c e b hG hP hA (fun w hw => ⟨(hT' w hw).2.1, (hT' w hw).2.2.2.2.1⟩)
    (hL c e).2.1.1 (fam.σ i₀) (fun w hw => ((fam.comp i₀).2.2.2 w (F₀.bad w hw).1).2.1) (fun w hw => (hc w hw).2.1)
    (fun w hw => (he w hw).2.1) m)
  exact ⟨{
    d := F₀.loc T' c e b
    same := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    m := m
    m_pos := Nat.succ_le_succ (Nat.zero_le _)
    ok := loc_ok F₀ T' c e b (fun w hw => (hT' w hw).2.2.2.2) (fun w hw => (hc w hw).1) fun w hw => (he w hw).1
    mok := loc_mok F₀ T' c e b hCone (hM0 hR E hE n hn π S F₀) (fun w hw => ⟨(hT' w hw).2.1, (hT' w hw).2.2.2.1⟩)
      fun w hw => (hc w hw).1
    T_ne := hne
    T_in := fun w hw => ⟨(hT' w hw).1, (hT' w hw).2.1, (hT' w hw).2.2.1, (hT' w hw).2.2.2.1⟩
    T_le := hTle
    levOff := hL c e
    fam := fam'
    R := R
    i₀ := i₀
    comp := hi₀
    v := v
    v_ne := hv0
    uv := hv1
    vblk := hv2
    choiceT := fun i s₁ s₂ Pa Pb D h w hw s ha ξa ξb hj h0 =>
      (hc w hw).2.2 i s ha ξa ξb (hZ i w s₁ s₂ Pa Pb D (hcand h) hw ξa ξb hj) h0
    choiceS := fun w hw => by
      obtain ⟨P, h1, h2⟩ := (he w hw).2.2.1
      exact ⟨P, h1, fun i s₁ s₂ Pa Pb D h => h2 i s₁ s₂ Pa Pb D (hcand h)⟩
    choiceM := fun i s₁ s₂ Pa Pb D h => ⟨fun w hw => by
        have h1 := (he w hw).2.2.2 i s₁ s₂ Pa Pb D (hcand h)
        have h2 : mS w ≤ F₀.d₀.S₀.sup mS := Finset.le_sup hw
        omega, fun w hw => by
        have h1 := hm₀ i s₁ s₂ Pa Pb D (hcand h) w hw
        omega⟩ }⟩
end UpperTheory.HeckeLevelFrameExistence
