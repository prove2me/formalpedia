-- Prove2me | solution 1 for GlobalTheory.AdSpan.span_any
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:33:09.16753+00:00
-- url     : https://prove2.me/submissions/6fd6e0f4-71c6-41f7-85eb-113d05aa188a

import Mathlib
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PureTensorOSmul
import Definitions.hex_6b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilFiniteVectorFixedPrincipalLevelCoeffSpaceStatement
import Definitions.hex_39.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLeviFlagOfMemParabolic
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_09.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCtxBase
import Definitions.hex_50.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeakWeilRepCarriesDerivativesVacuaFockVectors
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLaws
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormIntegrality
import Definitions.hex_76.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSpanThetaSeriesOfBoundedHolomorphicStatement
import Definitions.hex_7f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsContinuousRealScalarCharacterWeakWeilStatement
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPointsUnitaryCharacterEqDetPowerStatement
import Definitions.hex_8f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactTorusActsFockVectorRowHighestStatement
import Definitions.hex_ef.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HolomorphicUpToFactorOfLoweringKilledTorusWeightStatement
import Definitions.hex_e9.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StableFockSpanContainsRowHighestPolynomialsStatement
import Definitions.hex_96.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftFiniteVectorEqTranslateLevelDatumStatement
import Definitions.hex_c9.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameChangeWeakWeilRepresentationStatement
import Definitions.hex_1a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorsReframeSourceStatement
import Definitions.hex_32.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReframeVacuumAndLiftVectorStatement
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSeriesEqThetaLiftDefiniteGroupFormStatement
import Definitions.hex_cd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExtremalVectorValuesLoweringAndTorusStatement
import Definitions.hex_23.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharacterPlacesOddAndPrincipalLevelStatement
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_59.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSpanAndGoodRange
import Theorems.hex_0c.hex_78.Thm_GlobalTheory_AdSpan_span_std
import Theorems.hex_c1.hex_33.Thm_GlobalTheory_AdSpan_isB_onb
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_be.hex_0c.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_gram_eq
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_d4.hex_fd.Thm_Formalism_FourierDecayAlt_P_WittOrthonormalBasis_onb
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_95.hex_fd.Thm_Formalism_L2_Pj_FJ_gram_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_16.hex_98.Thm_Formalism_L2_Pj_gram_eq
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ae.hex_4e.Thm_GlobalTheory_AdSpan_reF_zero
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_DefLift_AllPlus_cart
import Theorems.hex_b0.hex_8b.Thm_GlobalTheory_Dict_Extend_gram_eq
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_b9.hex_91.Thm_GlobalTheory_FlagTransport_gram_eq
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_c5.hex_ae.Thm_GlobalTheory_FrameCplx_gram_eq
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e2.hex_0a.Thm_GlobalTheory_HermSign_gram_eq
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_14.hex_0d.Thm_GlobalTheory_Inertia_gram_eq
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_67.hex_44.Thm_GlobalTheory_Ker_Inhab_inhabitants
import Theorems.hex_4e.hex_10.Thm_GlobalTheory_LettersCheck_gram_eq
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c8.hex_d9.Thm_GlobalTheory_OneSpace_gram_eq
import Theorems.hex_fa.hex_7b.Thm_GlobalTheory_Published_gram_eq
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_b1.hex_69.Thm_GlobalTheory_RecDictModel_gram_eq
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_4d.hex_8e.Thm_GlobalTheory_SW_RecSum_Near_inf
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ce.hex_50.Thm_GlobalTheory_SnMass_Inhab_inhabitants
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_StdFrame_OrthFrame_gram_eq
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_29.hex_62.Thm_GlobalTheory_T_exists_frameChange_weakWeilRepresentation
import Theorems.hex_55.hex_e5.Thm_GlobalTheory_T_fockPolynomialVectors_reframeSource
import Theorems.hex_de.hex_86.Thm_GlobalTheory_T_reframe_vacuum_and_liftVector
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_89.hex_76.Thm_GlobalTheory_UnitFrameReal_gram_eq
import Theorems.hex_fd.hex_af.Thm_GlobalTheory_UnitFrame_gram_eq
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_29.hex_9c.Thm_PIW_FdPA_gram_eq
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ca.hex_50.Thm_PI_FrameInd_UPosW_gram_eq
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_cc.hex_c9.Thm_PI_StabSplit_gram_eq
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_d3.hex_23.Thm_ReciprocityTheory_L2DbarEstimates_E_ap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdSpan
variable {D : D7}
set_option maxHeartbeats 1000000
namespace GlobalTheory.AdSpan
theorem _root_.solution {S T : HSp D} (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) (θ : InfFam D) (hθ : IsInfFam θ)
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (hom : IsWeak ψ S T om) (hc : ContT ψ om)
    (b : Module.Basis (Fin S.rank) D.host.E S.V) (hb : StdFrame.OrthFrame (reS S b)) (hev : Even S.rank) (p₀ q₀ : ℕ)
    (hpq : p₀ + q₀ = T.rank) (hsig : T.SigOK) (hsigv : ∀ τ, T.sig (tauE D τ) = (p₀, q₀))
    (hsz : 4 * (Module.finrank ℚ D.host.E * T.rank) + 4 ≤ S.rank) (hn : T.rank ≤ S.rank)
    {Sp : D.what₂.Tau → SPar} (M : DSModel T Sp) (hε : ∀ τ a, M.ε τ a = decide ((a : ℕ) < p₀))
    (BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (hBS : ∀ τ, (BS τ)ᴴ * gramAt D S τ * BS τ = 1)
    (ΛS : Lt D.host.E S.rank) (hΛS : (ΛS : Set (Fin S.rank → D.host.E)) = L0c D S)
    (ΛT : Lt D.host.E T.rank) (hsd : IsSelfDualC T ΛT)
    (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D))
    (hβS : Formalism.L2.DIV.IsFrame βS ΛS) (hβT : Formalism.L2.DIV.IsFrame βT ΛT)
    (Pg Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (ξ : ∀ PP : Formalism.L2.DIV.Pl D.host.E, (Formalism.L2.DIV.kP PP)ˣ →* ℂˣ) (hPg : Pg.Nonempty)
    (hodd : ∀ PP, PP ∈ Pg ∨ PP ∈ Q → (2 : 𝓞 D.host.E) ∉ PP.asIdeal) (f₀ f : WO S T → ℂ)
    (hf : IsThPVecOf ψ θ S T (fun _ => 1) (cart M) (ΛS : Set (Fin S.rank → D.host.E))
      (ΛT : Set (Fin T.rank → D.host.E)) βS βT Pg Q ξ f₀ f)
    (ap am : D.what₂.Tau → ℕ → ℕ)
    (pt : MvPolynomial (FVar D T.rank S.rank) ℂ → WO S T → ℂ) (U : Submodule ℂ (MvPolynomial (FVar D T.rank S.rank) ℂ))
    (hpt : ∀ P, pt P = pureTensorO ψ θ S T (fun _ => 1) (cart M) BS (onb M) f P)
    (Δ : MvPolynomial (FVar D T.rank S.rank) ℂ)
    (hΔe : Δ = Formalism.IndefR.Datum.delta (fun τ => (T.sig (tauE D τ)).1) (fun τ => (T.sig (tauE D τ)).2) ap am)
    (hΔ : Δ ∈ U) (hU : ∀ h ∈ GinfC S, ∀ P ∈ U, ∃ P' ∈ U, om (h, 1) (pt P) = pt P')
    (φ : GA D T → ℂ) (hk : LowKilled θ T (revB p₀ (onb M)) φ)
    (hw : ∀ (ρ : D.what₂.Tau) (s : Fin T.rank → ℝ), ∃ l : ℂ,
      om (1, torAt θ T (revB p₀ (onb M)) ρ s) (pt Δ) = l • pt Δ ∧ ∀ g, φ (g * torAt θ T (revB p₀ (onb M)) ρ s) = l * φ g)
    (hl : ∀ γ ∈ GQ T, ∀ g, φ (γ * g) = φ g)
    (hlev : ∀ k ∈ GfC T, Lev.finE T k ∈ Formalism.L2.DIV.St βT → (∀ PP ∈ Pg, Formalism.L2.DIV.redFn βT PP (Lev.finE T k) = 1) →
      om (1, k) f = f ∧ ∀ g, φ (g * k) = φ g)
    (hbd : ∃ K : ℝ, ∀ g, ‖φ g‖ ≤ K) :
    φ ∈ Submodule.span ℂ {ψ : GA D T → ℂ | ∃ (h : GA D S) (P : MvPolynomial (FVar D T.rank S.rank) ℂ), P ∈ U ∧
      ψ = fun g => om (h, g) (pt P) 0} := by
  subst hΔe
  obtain ⟨C₀, hp0, hq0, hAA, -⟩ := GlobalTheory.Ker.Inhab.inhabitants.1 D (reS S b) T _ _ ΛT hb.gram_eq hev hpq hsig hsigv hsd
  subst hp0
  let C : Ctx (reS S b) T := { C₀ with ψ := ψ, std := hψ, θ := θ, inf := hθ }
  obtain ⟨hB, hs⟩ := isB_onb C M hε
  obtain ⟨e, he, hom'⟩ := GlobalTheory.T.exists_frameChange_weakWeilRepresentation D S T b
  obtain ⟨om', hw', hc', hre⟩ := hom' ψ om hom hc
  obtain ⟨BS', hBS', hpt'⟩ := GlobalTheory.T.fockPolynomialVectors_reframeSource D S T b ψ θ hθ BS
  obtain ⟨βS', hβS', hvec⟩ := GlobalTheory.T.reframe_vacuum_and_liftVector D S T b hb ψ θ _ ΛS _ βS βT Pg Q ξ _ _ hΛS hβS hf
  have hg : ∀ τ, gramAt D (reS S b) τ = 1 := fun τ => by
    unfold gramAt
    rw [hb.gram_eq, Matrix.map_one _ (map_zero _) (map_one _)]
  have key := span_std C om' hw' hc' hsig hsz hn _ hB BS' (fun τ => by
      have := hBS' τ
      rwa [hBS, hg, Matrix.mul_one] at this) ΛT hsd hAA βS' βT hβS' hβT Pg Q ξ hPg hodd _ _
    (by rw [hs]; exact hvec) (fun τ => (T.sig (tauE D τ)).1) (fun τ => (T.sig (tauE D τ)).2) ap am
    (fun τ => by rw [hsigv]) (fun τ => by rw [hsigv]; exact hq0.symm)
    (fun P => reF S T b (pt P)) U (fun P => by rw [hs]; exact (congrArg (reF S T b) (hpt P)).trans (hpt' _ _ _ P).symm) hΔ
    (fun h hh P hP => by
      obtain ⟨P', h1, h2⟩ := hU _ ((he h).2 hh) P hP
      exact ⟨P', h1, by rw [hre, h2]⟩)
    φ hk
    (fun ρ s => by
      obtain ⟨l, h1, h2⟩ := hw ρ s
      refine ⟨l, ?_, h2⟩
      rw [hre, map_one e]
      exact (congrArg (reF S T b) h1).trans (map_smul _ _ _))
    hl
    (fun k hk h1 h2 => by
      obtain ⟨h3, h4⟩ := hlev k hk h1 h2
      exact ⟨by rw [hre, map_one e, h3], h4⟩)
    hbd
  refine Submodule.span_mono ?_ key
  rintro _ ⟨h, P, hP, rfl⟩
  exact ⟨e h, P, hP, funext fun g => by rw [hre, reF_zero]⟩
end GlobalTheory.AdSpan
