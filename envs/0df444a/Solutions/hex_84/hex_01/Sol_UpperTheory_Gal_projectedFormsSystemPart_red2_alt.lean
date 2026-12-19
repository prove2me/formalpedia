-- Prove2me | solution 1 for UpperTheory.Gal.projectedFormsSystemPart.red2_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T03:29:07.880858+00:00
-- url     : https://prove2.me/submissions/06208469-4aa5-4ba9-8f88-205a9327f6b1

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_05.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PlainTorsionPairs_OffSelf
import Definitions.hex_1a.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_AutomorphicPointGalois
import Definitions.hex_34.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_BFixOf
import Definitions.hex_1f.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_TNiceSmall
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_IsAutCsdA
import Definitions.hex_95.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PlainTorsionPairs_IrrArithPointsAutomorphicAway
import Definitions.hex_66.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_ArithmeticPointClassicality
import Definitions.hex_f5.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_EndPtOf
import Theorems.hex_c3.hex_7a.Thm_UpperTheory_Gal_projectedFormsSystemPart_niceAt2_alt
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_df.hex_d5.Thm_Formalism_L2_G_Model_w_ne
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_d0.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_Arith_Lev_DGamLcm_ok
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_6f.hex_cc.Thm_Formalism_MainNotions_Pf14_w_ne
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_7b.hex_2b.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_w_ne
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_4b.hex_b0.Thm_GlobalTheory_Chain_LiftReg_Tame_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_a0.hex_86.Thm_GlobalTheory_HCParam_Transposable_comp
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_a5.hex_bb.Thm_GlobalTheory_TypeSum_IsAvg_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_e6.hex_0b.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_ext
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_75.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_w_ne
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_9f.hex_0b.Thm_UpperTheory_V_J_denseOf
import Theorems.hex_35.hex_d9.Thm_UpperTheory_V_J_fixLe
import Theorems.hex_7a.hex_18.Thm_UpperTheory_V_J_fixOf_alt
import Theorems.hex_8f.hex_b6.Thm_UpperTheory_V_J_redAbs
import Theorems.hex_a0.hex_04.Thm_UpperTheory_V_J_wtEx
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_c2.hex_c8.Thm_UpperTheory_V_Ws_Eb_IsTan_comp
import Theorems.hex_70.hex_9a.Thm_UpperTheory_V_Z_Bc_IndWeakQ_d
import Theorems.hex_39.hex_b6.Thm_UpperTheory_V_Base_places
import Theorems.hex_9f.hex_e8.Thm_UpperTheory_V_Chr_clsFacts
import Theorems.hex_6b.hex_5d.Thm_UpperTheory_V_Fr_flag_loc
import Theorems.hex_94.hex_96.Thm_UpperTheory_V_Pr_GalLink_mem_range_resP
import Theorems.hex_2a.hex_7e.Thm_UpperTheory_V_Pr_galEmb_resP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Pr UpperTheory.V.Alg UpperTheory.V.J UpperTheory.V.Th

private theorem nb_max {l : ℕ} [Fact l.Prime] (x : nb l) : x ∈ maximalIdeal (nb l) ↔ ‖(x : Qbar l)‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne x.2 fun e => h ?_
    have hx : (x : Qbar l) ≠ 0 := fun h0 => by simp [h0] at e
    have hi : (x : Qbar l)⁻¹ ∈ nb l := by
      change ‖(x : Qbar l)⁻¹‖ ≤ 1
      rw [norm_inv, e, inv_one]
    exact IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ hx))
  · intro h hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h1 := congrArg (fun t : nb l => ‖(t : Qbar l)‖) hy
    simp only [MulMemClass.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at h1
    have h2 : ‖(y : Qbar l)‖ ≤ 1 := y.2
    nlinarith [norm_nonneg (x : Qbar l), norm_nonneg (y : Qbar l)]

private theorem flag_int {l : ℕ} [Fact l.Prime] {H : Type} [Group H] {n : ℕ} (r : H →* Matrix (Fin n) (Fin n) (Qbar l))
    (ψ : Fin n → H →* (Qbar l)ˣ) (g₀ : H) (hr : ∀ s i j, ‖r s i j‖ ≤ 1) (hψ : ∀ i s, ‖((ψ i s : (Qbar l)ˣ) : Qbar l)‖ ≤ 1)
    (hu : ∀ i j, i ≠ j → 1 ≤ ‖((ψ i g₀ : (Qbar l)ˣ) : Qbar l) - ψ j g₀‖)
    (hd : ∀ i, ‖r g₀ i i - ψ i g₀‖ < 1) (ho : ∀ i j, i ≠ j → ‖r g₀ i j‖ < 1)
    (hord : ∀ g, Fr.ordProd r (fun i s => ((ψ i s : (Qbar l)ˣ) : Qbar l)) g = 0) : W.HasFlag r.toHomUnits ψ := by
  let j : nb l →+* Qbar l := (nb l).subtype
  have hj : Function.Injective j := Subtype.val_injective
  let rC : H →* Matrix (Fin n) (Fin n) (nb l) :=
    { toFun := fun s => Matrix.of fun a b => ⟨r s a b, hr s a b⟩
      map_one' := by
        refine Matrix.map_injective (f := j) hj ?_
        ext a b
        change r 1 a b = ((1 : Matrix (Fin n) (Fin n) (nb l)).map j) a b
        rw [map_one, Matrix.map_one _ (map_zero j) (map_one j)]
      map_mul' := fun s t => by
        refine Matrix.map_injective (f := j) hj ?_
        have h : ∀ s, (Matrix.of fun a b => (⟨r s a b, hr s a b⟩ : nb l)).map j = r s := fun s => by
          ext a b
          rfl
        refine (h _).trans ?_
        change r (s * t) = j.mapMatrix (_ * _)
        rw [map_mul j.mapMatrix]
        change _ = Matrix.map _ _ * Matrix.map _ _
        rw [h, h, map_mul] }
  have hrC : ∀ s, j.mapMatrix (rC s) = r s := fun s => by
    ext a b
    rfl
  let ψC : Fin n → H →* (nb l)ˣ := fun i =>
    { toFun := fun s => ⟨⟨ψ i s, hψ i s⟩, ⟨ψ i s⁻¹, hψ i s⁻¹⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
      map_one' := by ext; simp
      map_mul' := fun s t => by ext; simp }
  have hψC : ∀ i, W.pushCh j (ψC i) = ψ i := fun i => by
    ext s
    rfl
  have hfl : W.HasFlag rC.toHomUnits ψC := by
    refine Fr.flag_loc rC ψC g₀ (fun a b hab => ?_) ?_ fun g => ?_
    · by_contra hn
      have h1 := (nb_max _).1 hn
      exact absurd (hu a b hab) (not_le.2 h1)
    · have hdg : (rC g₀).map (residue (nb l)) = Matrix.diagonal fun i => residue (nb l) (ψC i g₀ : (nb l)ˣ) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          rw [Matrix.diagonal_apply_eq, Matrix.map_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, nb_max]
          exact hd a
        · rw [Matrix.diagonal_apply_ne _ hab, Matrix.map_apply, residue_eq_zero_iff, nb_max]
          exact ho a b hab
      rw [hdg, Matrix.charpoly_diagonal]
    · refine Matrix.map_injective (f := j) hj ?_
      change j.mapMatrix _ = j.mapMatrix 0
      rw [← Fr.ordProd_map, map_zero]
      simp only [hrC]
      exact hord g
  obtain ⟨g, hg⟩ := hfl
  have key : ∀ s a b, (Matrix.GeneralLinearGroup.map j g * r.toHomUnits s * (Matrix.GeneralLinearGroup.map j g)⁻¹ :
      GL (Fin n) (Qbar l)) a b = j ((g * rC.toHomUnits s * g⁻¹ : GL (Fin n) (nb l)) a b) := fun s a b => by
    have h1 : r.toHomUnits s = Matrix.GeneralLinearGroup.map j (rC.toHomUnits s) := Units.ext (hrC s).symm
    rw [h1, ← map_inv, ← map_mul, ← map_mul]
    rfl
  refine ⟨Matrix.GeneralLinearGroup.map j g, fun s => ⟨fun a b hab => ?_, fun a => ?_⟩⟩
  · rw [key, (hg s).1 a b hab, map_zero]
  · rw [key, (hg s).2 a]
    rfl

private theorem w_ne {k : Type} [Field k] {n : ℕ} (hn : n = 2 ∨ n = 3) (a : kˣ) (ha : a ^ 2 ≠ 1)
    (i j : Fin n) (hij : i ≠ j) : a ^ Fr.w n i ≠ a ^ Fr.w n j := by
  intro h
  have h1 : a ^ (Fr.w n i - Fr.w n j) = 1 := by rw [_root_.zpow_sub, h, mul_inv_cancel]
  have h2 : Fr.w n i - Fr.w n j ∣ 2 := by
    clear h h1
    revert i j
    rcases hn with rfl | rfl <;> decide
  obtain ⟨c, hc⟩ := h2
  apply ha
  have h3 : a ^ (2 : ℤ) = 1 := by rw [hc, _root_.zpow_mul, h1, _root_.one_zpow]
  exact_mod_cast h3

section Pt

variable {l : ℕ} [Fact l.Prime] {c : Coef l} {F : Fr.Frame l (ResidueField c.O)} {n : ℕ} (S : Fr.Space c.O F n)

private theorem small_of_res (ξ : S.A →ₐ[c.O] Qbar l) (h : IntPt S ξ) (b : S.B) (hb : res c.O S.R (b : S.R) = 0) :
    ‖ξ (S.inc b)‖ < 1 :=
  h.2 b ((res_eq_zero_iff c.O S.R _).1 hb)

private theorem big_of_res (ξ : S.A →ₐ[c.O] Qbar l) (h : IntPt S ξ) (b : S.B) (hb : res c.O S.R (b : S.R) ≠ 0) :
    1 ≤ ‖ξ (S.inc b)‖ := by
  obtain ⟨a, ha⟩ := IsCO.res_surj (O := c.O) (b : S.R)
  have hu : IsUnit a := by
    by_contra hn
    have h1 : algebraMap c.O S.R a ∈ maximalIdeal S.R := fun h' => hn (isUnit_of_map_unit _ _ h')
    exact hb ((res_eq_zero_iff c.O S.R _).2 (by simpa using Ideal.add_mem _ ha h1))
  obtain ⟨a', ha'⟩ := hu.exists_right_inv
  have e : ∀ t : c.O, ξ (algebraMap c.O S.A t) = algebraMap c.O (Qbar l) t := fun t => ξ.commutes t
  have h1 : ‖algebraMap c.O (Qbar l) a‖ = 1 := by
    have h2 : ‖algebraMap c.O (Qbar l) a‖ ≤ 1 := by rw [← e]; exact h.1 _
    have h3 : ‖algebraMap c.O (Qbar l) a'‖ ≤ 1 := by rw [← e]; exact h.1 _
    have h4 : ‖algebraMap c.O (Qbar l) a‖ * ‖algebraMap c.O (Qbar l) a'‖ = 1 := by
      rw [← norm_mul, ← map_mul, ha', map_one, norm_one]
    nlinarith [norm_nonneg (algebraMap c.O (Qbar l) a), norm_nonneg (algebraMap c.O (Qbar l) a')]
  have h5 : ‖ξ (S.inc (b - algebraMap c.O S.B a))‖ < 1 := h.2 _ ha
  rw [map_sub, map_sub, AlgHom.commutes, e] at h5
  by_contra hn
  have h6 := IsUltrametricDist.norm_add_le_max (ξ (S.inc b)) (-(ξ (S.inc b) - algebraMap c.O (Qbar l) a))
  rw [norm_neg, ← sub_eq_add_neg, sub_sub_cancel, h1] at h6
  exact absurd h6 (not_le.2 (max_lt (not_le.1 hn) h5))

private theorem pt_flag (ξ : S.A →ₐ[c.O] Qbar l) (hV : VPt S ξ) (hn : n = 2 ∨ n = 3) (v : F.V) (g₀ : F.Gv v)
    (hg : F.Ψ (F.loc v g₀) ^ 2 ≠ 1) :
    W.HasFlag ((ptRep S ξ).r.comp (F.loc0 v)).toHomUnits ((ptRep S ξ).ψ v) := by
  have hb : ∀ i g, res c.O S.R (S.ψB v i g : S.R) = ((F.Ψ (F.loc v g) ^ Fr.w n i : (ResidueField c.O)ˣ) : ResidueField c.O) :=
    fun i g => S.lift.2.1.2 v i g
  have ha : ∀ g i, res c.O S.R (S.aB g i : S.R) = ((F.Ψ g ^ Fr.w n i : (ResidueField c.O)ˣ) : ResidueField c.O) :=
    fun g i => S.lift.2.1.1 g i
  refine flag_int _ _ g₀ (fun s i j => hV.1.1 _) (fun i s => hV.1.1 _) (fun i j hij => ?_) (fun i => ?_) (fun i j hij => hV.2 _ i j hij)
    fun g => (ptRep S ξ).ord v g
  · have h1 := big_of_res S ξ hV.1 (S.ψB v i g₀ - S.ψB v j g₀) (by
      intro h0
      have h2 : res c.O S.R (S.ψB v i g₀ : S.R) = res c.O S.R (S.ψB v j g₀ : S.R) := by
        rw [← sub_eq_zero, ← map_sub]
        exact h0
      rw [hb, hb] at h2
      exact w_ne hn _ hg i j hij (Units.ext h2))
    rw [map_sub, map_sub] at h1
    exact h1
  · have h1 := small_of_res S ξ hV.1 (S.aB (F.loc0 v g₀) i - S.ψB v i g₀) (by
      change res c.O S.R ((S.aB (F.loc0 v g₀) i : S.R) - (S.ψB v i g₀ : S.R)) = 0
      rw [map_sub, hb, ha, sub_eq_zero]
      rfl)
    rw [map_sub, map_sub] at h1
    exact h1

end Pt

private theorem det_comap {n : ℕ} {A G H : Type} [CommRing A] [Group G] [Group H]
    (ρ : G →* Matrix (Fin n) (Fin n) A) (p : H →* G) (τ : H →* Matrix (Fin n) (Fin n) A)
    (h : ∀ g, τ g = ρ (p g)) : (W.GDet.ofRep ρ).comap p = W.GDet.ofRep τ := by
  refine W.GDet.ext fun C _ _ x => ?_
  change (W.GDet.repAlg ρ C (MonoidAlgebra.mapDomainRingHom C p x)).det = (W.GDet.repAlg τ C x).det
  congr 1
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g r =>
    ext i j
    simp [W.GDet.repAlg, h]

private theorem tw_flag {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
    {F : Fr.Frame l (ResidueField O)} {n : ℕ} {G : W.GFrame l} {r : W.Resid G O n} (K : TwLink F r)
    {A : Type} [CommRing A] [Algebra O A] (ρ : Fr.NRep F n A) (v : G.Vl)
    (h : W.HasFlag (ρ.r.comp (F.loc0 (K.e v))).toHomUnits (ρ.ψ (K.e v))) :
    W.HasFlag ((K.tw ρ).toHomUnits.comp (G.φ v)) (K.twψ ρ v) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun s => ?_⟩
  have key : ∀ i j, (g * ((K.tw ρ).toHomUnits.comp (G.φ v)) s * g⁻¹ : GL (Fin n) A) i j =
      ((K.κA A (G.φ v s) : Aˣ) : A) *
        (g * (ρ.r.comp (F.loc0 (K.e v))).toHomUnits (K.lam v s) * g⁻¹ : GL (Fin n) A) i j := fun i j => by
    change ((g : Matrix (Fin n) (Fin n) A) * (((K.κA A (G.φ v s) : Aˣ) : A) • ρ.r (K.π (G.φ v s))) *
      ((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)) i j =
      _ * ((g : Matrix (Fin n) (Fin n) A) * ρ.r (F.loc0 (K.e v) (K.lam v s)) *
      ((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)) i j
    rw [K.lam_loc, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [key, (hg _).1 i j hij, mul_zero]
  · rw [key, (hg _).2 i, mul_comm]
    rfl

private theorem val_dvd {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {a b : ℕ} (h : a ∣ b)
    (ha : A.valuation (a : Ω) < 1) : A.valuation (b : Ω) < 1 := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, map_mul]
  exact mul_lt_one_of_lt_of_le ha ((A.valuation_le_one_iff _).2 (natCast_mem A c))

private theorem unramified_at_base_place {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O]
    [IsLocalRing O] [Algebra ℤ_[l] O] {N M : ℕ} [NeZero N] (e : ℕ) (ψ : DirichletCharacter O N) (h : l * N ∣ M)
    {η : G ℚ Ω →* ℤˣ} {σ g₁ : G ℚ Ω} {B : ValuationSubring Ω}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra L Ω] [IsAlgClosure L Ω] {Φ : Fr.Frame l (ResidueField O)}
    (k : GalLink η (Chr.Psi l e (Chr.dirG ℚ Ω ψ)) σ g₁ B M L Φ) (A : ValuationSubring Ω)
    (hA : ¬ A.valuation (M : Ω) < 1) (g : G L Ω) (hg : g ∈ Ine (F := L) A) : k.p0 g = 1 := by
  have hl : ¬ A.valuation (l : Ω) < 1 := fun h' => hA (val_dvd A ((dvd_mul_right l N).trans h) h')
  have hg' : galEmb ℚ L Ω g ∈ Ine (F := ℚ) A := hg
  have h1 : cycZ ℚ Ω l (galEmb ℚ L Ω g) = 1 := (Base.places ℚ Ω l A).2.2.2 hl hg'
  have h2 : Chr.cls ℚ Ω N (galEmb ℚ L Ω g) = 1 :=
    (Chr.clsFacts ℚ Ω N).2.2.2.2 A (fun h' => hA (val_dvd A ((dvd_mul_left N l).trans h) h')) hg'
  have h3 : Chr.Psi l e (Chr.dirG ℚ Ω ψ) (galEmb ℚ L Ω g) = 1 := by simp [Chr.Psi, Chr.dirG, chiO, h1, h2]
  refine Subtype.ext ?_
  change toUpl Ω L (W.resP L Ω g) ∈ k.p.ker
  rw [k.p_ker]
  refine Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨A, hl, hg', ?_, ?_⟩)
  · exact (k.mem_range_resP _).1 ⟨_, rfl⟩
  · exact (congrArg (Units.map (residue O).toMonoidHom) h3).trans (map_one _)

private theorem irr_of_mat {Γ H k : Type} [Group Γ] [Group H] [Field k] {n : ℕ} [NeZero n] (ρ : Γ →* GL (Fin n) k) (p : H →* Γ)
    (hp : Function.Surjective p) (h : MatIrr ⊤ (W.mat ρ)) : Af.IsIrr (ρ.comp p) := by
  refine ⟨top_ne_bot, fun _ _ _ => Submodule.mem_top, fun U _ hU => h U fun g _ v hv => ?_⟩
  obtain ⟨t, rfl⟩ := hp g
  exact hU t v hv
end

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Pr UpperTheory.V.Alg UpperTheory.V.J UpperTheory.V.Th
open UpperTheory UpperTheory.Gal UpperTheory.Gal.projectedFormsSystemPart
namespace UpperTheory.Gal.projectedFormsSystemPart
theorem _root_.solution :
    GlobalTheory.Published.GlobalArtinReciprocity → _root_.UpperTheory.V.Th.DenseThresholdMainCase → _root_.UpperTheory.Gal.projectedFormsSystemPart.Red2Alt := by
  intro hG hC Ω _ _ _ l _ ι c _ N _ e ψ η σ g₁ B M hL L _ _ _ _ _ Φ k c₁ _ f ka R hW hK φ hPhi hSurj J hAll hDim hDense hEnd ξ hξ hTI a ha
  obtain ⟨h, hInc, hFree⟩ := wtEx hG Ω l ι c N e ψ η σ g₁ B M hL L Φ k c₁ f ka R hW hK
  have hNice := _root_.UpperTheory.Gal.projectedFormsSystemPart.niceAt2_alt Ω l ι c N e ψ η σ g₁ B M hL L Φ k c₁ f ka R hW hK φ hPhi hEnd h
  have hFix := _root_.UpperTheory.V.J.fixOf_alt hC Ω l ι c N e ψ η σ g₁ B M hL L Φ k c₁ f ka R hW hK
  have hN : IsNoetherianRing R.B₀.B := IsCO.toIsNoetherian (O := c₁.O)
  have hD : DenseB R.S (J.map φ) (fun y => W.UniversalOrdinaryDeterminantRing.Pt.Good (y.comp φ) h) :=
    @denseOf l _ c₁ R.B₀.B R.S.B _ hN _ _ _ φ J (1 + 3 * (Φ.ext f).d) (fun x => W.UniversalOrdinaryDeterminantRing.Pt.Good x h) hSurj hDim (hDense h hInc)
  refine redAbs l c₁ (Φ.ext f) R.C₀ 3 R.ok (Or.inr rfl) R.S (J.map φ) (fun y => W.UniversalOrdinaryDeterminantRing.Pt.Good (y.comp φ) h) hAll hD ?_ ξ hξ hTI (φ a) (Ideal.mem_map_of_mem _ ha)
  intro ζ hV hT _ hGd
  obtain ⟨h1, h2⟩ := hNice ζ hV hT _ rfl hGd (hFree _ hGd)
  exact fixLe l c₁ (Φ.ext f) R.C₀ 3 R.ok (Or.inr rfl) R.S ζ hV.1 hT (hFix ζ _ hV.1 h1 h2)
end UpperTheory.Gal.projectedFormsSystemPart
