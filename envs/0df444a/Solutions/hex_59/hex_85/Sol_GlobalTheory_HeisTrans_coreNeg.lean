-- Prove2me | solution 1 for GlobalTheory.HeisTrans.coreNeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T00:33:50.02601+00:00
-- url     : https://prove2.me/submissions/a21db2f2-4b93-42f2-8392-6ce5974452ba

import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_71.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrT
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_84.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetsUnitVacuumEqScaledThetaJets
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_7f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumRealRestrictionGaussianEntireStatement
import Definitions.hex_b8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMonomialAtOriginGaussianEntireOrthonormalStatement
import Definitions.hex_bd.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumConjOfNegHermitianSpace
import Definitions.hex_26.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVectorNegHermitianSpaceConjMonomial
import Definitions.hex_2f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationVacuumSignInertPlaces
import Definitions.hex_85.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UnitaryDatumNumbersForSupBounds
import Definitions.hex_88.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergRootSmulFiniteRationalLatticeDecompStatement
import Definitions.hex_29.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DeltaOrthonormalCoordsMemLatticeOfFiniteRationalStatement
import Definitions.hex_bb.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EntireEqOfMonomialDerivationsAtZeroEqStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergTranslateFiniteRationalRealGaussianStatement
import Definitions.hex_b1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualImageOrthonormalFrameLatticeStatement
import Definitions.hex_70.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteHeisenbergTranslateSelfDualVacuumFockJets
import Theorems.hex_3a.hex_26.Thm_GlobalTheory_HeisTrans_latO_negSp_le
import Theorems.hex_e0.hex_64.Thm_GlobalTheory_HeisTrans_core
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_1a.hex_9e.Thm_Formalism_CountingSumsFrames_RoomIProof_core
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_34.hex_9c.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_core
import Theorems.hex_3c.hex_85.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_core
import Theorems.hex_b0.hex_33.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_core
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_75.hex_56.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_core
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_1b.hex_00.Thm_Formalism_FourierDecayAlt_P_NthRootMeasurability_core
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_22.hex_2b.Thm_Formalism_GM_M_SSD_Good_prod
import Theorems.hex_99.hex_fb.Thm_Formalism_GM_M_SSD_SFree_prod
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_08.hex_e1.Thm_Formalism_L2_G_CmpLeft_core
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_43.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_prod
import Theorems.hex_a7.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_prod
import Theorems.hex_28.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_prod
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
import Theorems.hex_b3.hex_65.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_core
import Theorems.hex_06.hex_e2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_core
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_bb.hex_ed.Thm_Formalism_MainNotions_Gaps_LevGap_conj_conj
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_prod
import Theorems.hex_30.hex_2c.Thm_Formalism_MainNotions_PlaneGram_Slope_prod
import Theorems.hex_c8.hex_a4.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_monomial
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial
import Theorems.hex_a2.hex_0e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_prod
import Theorems.hex_ba.hex_b7.Thm_Formalism_MainNotions_UnusedSlot33_CMIdealEquivalence_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_a9.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_prod
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_0e.hex_75.Thm_GlobalTheory_FinWeil_GamAlg_conj_conj
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_2f.hex_a4.Thm_GlobalTheory_FockConj_pureTensorO_negSp_monomial
import Theorems.hex_97.hex_0b.Thm_GlobalTheory_GalTheta_Period_period
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_dc.hex_2c.Thm_GlobalTheory_Mem_Chr_AntiExist_conj_conj
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_Mem_DetClass_conj_conj
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_e3.hex_f5.Thm_GlobalTheory_Mem_InfGroup_conj_conj
import Theorems.hex_c1.hex_d6.Thm_GlobalTheory_NormSum_UnramHecke_conj_conj
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_a7.hex_3a.Thm_GlobalTheory_RatRow_conj_conj
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_11.hex_86.Thm_GlobalTheory_VacConj_heisO_conj
import Theorems.hex_29.hex_ee.Thm_GlobalTheory_VacConj_isVacO_conj_negSp
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_29.hex_64.Thm_PI_SzEatI_W_core
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
noncomputable section
open GlobalTheory GlobalTheory.HeisTrans
open GlobalTheory.FockPos
variable {D : D7}
namespace GlobalTheory.HeisTrans
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D)
    (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
    (frS : GL (Fin S.rank) D.host.E) (frT : GL (Fin T.rank) D.host.E)
    (hS : Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) frS.1 * S.gram * frS.1 = 1)
    (hT : Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) frT.1 * T.gram * frT.1 = 1)
    (hcS : ∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) (hcT : ∀ τ, IsCartanInv (gramAt D T τ) (sT τ))
    (Ls : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (Lt : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
    (hLs : SD D Ls) (hLt : SD D Lt) (δ : ℂ) (hδ : δ ≠ 0)
    (Θ₀ : Formalism.MainNotions.TaylorLogMetric.VC D S.rank T.rank → ℂ) (hΘ : Differentiable ℂ Θ₀) (c : ℂ) (F : WO (negSp S) T → ℂ)
    (hF : IsVacO ψ θ (negSp S) T (fun τ => -sS τ) sT (GlobalTheory.MovedDict.inV frS Ls) (GlobalTheory.MovedDict.inV frT Lt) F)
    (hj : ∀ k : FVar D T.rank S.rank →₀ ℕ, pureTensorO ψ θ (negSp S) T (fun τ => -sS τ) sT (GlobalTheory.FockPos.frAt frS)
      (GlobalTheory.FockPos.frAt frT) F (MvPolynomial.monomial k 1) 0 =
        c * starRingEnd ℂ ((k.prod fun v e => GlobalTheory.FunObj.period δ v.1 ^ e) *
          Formalism.MainNotions.GL3Theta.applyAt0 D (MvPolynomial.monomial k 1) Θ₀))
    (n : ℕ) (hn : 0 < n) (w : WO S T)
    (hw : n • w ∈ latO (negSp S) T (GlobalTheory.MovedDict.inV frS Ls) (GlobalTheory.MovedDict.inV frT Lt) (fun _ => True)) :
    ∃ (ζ : ℂ) (s : Formalism.MainNotions.TaylorLogMetric.VC D S.rank T.rank), (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) ∧
      n • s ∈ Formalism.MainNotions.TaylorLogMetric.La D (Formalism.MainNotions.TaylorLogMetric.tor0 D D.host.ccK δ) Ls Lt ∧
      ∀ k : FVar D T.rank S.rank →₀ ℕ, pureTensorO ψ θ (negSp S) T (fun τ => -sS τ) sT (GlobalTheory.FockPos.frAt frS)
        (GlobalTheory.FockPos.frAt frT) (heisO ψ (negSp S) T w F) (MvPolynomial.monomial k 1) 0 =
        c * starRingEnd ℂ ((k.prod fun v e => GlobalTheory.FunObj.period δ v.1 ^ e) *
          Formalism.MainNotions.GL3Theta.applyAt0 D (MvPolynomial.monomial k 1)
          (fun z => ζ * Formalism.MainNotions.TaylorLogMetric.U D (Formalism.MainNotions.TaylorLogMetric.tor0 D D.host.ccK δ) s Θ₀ z)) := by
  have hvac' := GlobalTheory.VacConj.isVacO_conj_negSp ψ θ S T sS sT _ _ F hF
  have hψn : ∀ a, ‖ψ a‖ = 1 := hF.1.1.2.1
  have hθ : IsInfFam θ := hF.2.inf
  have hj2 : ∀ k : FVar D T.rank S.rank →₀ ℕ, pureTensorO ψ θ S T sS sT (GlobalTheory.FockPos.frAt frS)
      (GlobalTheory.FockPos.frAt frT) (fun w => starRingEnd ℂ (F w)) (MvPolynomial.monomial k 1) 0 =
        starRingEnd ℂ c * ((k.prod fun v e => GlobalTheory.FunObj.period δ v.1 ^ e) *
          Formalism.MainNotions.GL3Theta.applyAt0 D (MvPolynomial.monomial k 1) Θ₀) := by
    intro k
    have h3 := hj k
    rw [GlobalTheory.FockConj.pureTensorO_negSp_monomial ψ θ S T sS sT _ _ F hF.1 hθ k 0] at h3
    have h4 := congrArg (starRingEnd ℂ) h3
    rw [Complex.conj_conj, map_mul, Complex.conj_conj] at h4
    exact h4
  obtain ⟨ζ, s, hζ, hs, hk⟩ := core ψ θ S T sS sT frS frT hS hT hcS hcT Ls Lt hLs hLt δ hδ Θ₀ hΘ _ _ hvac' hj2 n hn w
    (latO_negSp_le S T _ _ _ hw)
  refine ⟨ζ, s, hζ, hs, fun k => ?_⟩
  rw [GlobalTheory.FockConj.pureTensorO_negSp_monomial ψ θ S T sS sT _ _ _ hF.1 hθ k 0, ← GlobalTheory.VacConj.heisO_conj ψ hψn S T w F,
    hk k, map_mul, Complex.conj_conj]
end GlobalTheory.HeisTrans
