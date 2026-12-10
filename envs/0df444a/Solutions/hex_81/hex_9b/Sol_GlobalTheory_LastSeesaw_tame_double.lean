-- Prove2me | solution 1 for GlobalTheory.LastSeesaw.tame_double
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:14:09.202702+00:00
-- url     : https://prove2.me/submissions/e047bbc0-44e0-4735-b875-0b9d557b1bf1

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_9a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsWeilDatumConjNegHermitianSpaces
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_15.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumHermitianPair
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometry
import Definitions.hex_4d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaTensorRuleTargetOrthogonalSum
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergVacuumCommutantPreservesLatticeVacua
import Definitions.hex_de.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightOrthogonalSumComparableStatement
import Definitions.hex_ea.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameFunctionalVacuumIrreducibilityStatement
import Definitions.hex_76.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilKernelFunctionalSuperpositionIsTameStatement
import Definitions.hex_16.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastSeesawPeriodNonvanishing
import Theorems.hex_79.hex_46.Thm_GlobalTheory_LastSeesaw_integrable_norm_mul_pow
import Theorems.hex_0e.hex_fb.Thm_CompanionTheory_D_gk_RF_Cong_mul
import Theorems.hex_21.hex_2a.Thm_CompanionTheory_D_gk_RF_Lowers_mul
import Theorems.hex_08.hex_e6.Thm_CompanionTheory_D_gk_RF_PE_IntM_mul
import Theorems.hex_66.hex_57.Thm_CompanionTheory_D_gk_RF_Sc_mul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_d7.hex_82.Thm_Formalism_MainNotions_BridgeLemma_LocGen_pow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_10.hex_b6.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_pow
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_32.hex_e8.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_pow
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_54.hex_1a.Thm_GlobalTheory_FockCompare_RealChart_continuous_emb
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_52.hex_87.Thm_GlobalTheory_InertParity_Ev_pow
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_4f.hex_8e.Thm_GlobalTheory_IsoMean_continuous_emb
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_b1.hex_15.Thm_GlobalTheory_MemberAdelicTop_locallyCompact_secondCountable_t2
import Theorems.hex_c3.hex_2d.Thm_GlobalTheory_MixModel_OrthDec_continuous_emb
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_RatAut_IsRat_mul
import Theorems.hex_c8.hex_8c.Thm_GlobalTheory_RatAut_IsScalar_mul
import Theorems.hex_79.hex_a0.Thm_GlobalTheory_RowLev_PlFrame_ActsAs_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_74.hex_b1.Thm_GlobalTheory_T_unitaryQuotientHeight_orthogonalSum_comparable
import Theorems.hex_dd.hex_c6.Thm_GlobalTheory_T_weilKernelFunctional_superposition_isTame
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_UnRep_FullReps_Bd_mul
import Theorems.hex_a8.hex_fd.Thm_GlobalTheory_UnipApprox_Cond_mul
import Theorems.hex_d1.hex_3a.Thm_GlobalTheory_VecInv_Stab_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
open GlobalTheory GlobalTheory.LastSeesaw
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.LastSeesaw
theorem _root_.solution {S X T L : HSp D} (o : OrthDec X T L) {χS χX : (AE D)ˣ →* Circle} {omX : Om S X}
    (hX : IsWeilDatumO ψ S X χS χX omX) (vS : GlobalTheory.Unf.Vol S) (vT : GlobalTheory.Unf.Vol T) {φ : GA D S → ℂ} {u : GA D T → ℂ}
    (hφ : RapidDec S φ) (hu : RapidDec T u) :
    (∀ f, IsThetaFunO ψ S X f → Integrable (fun y : GA D S × GA D T => φ y.1 * u y.2 * omX (y.1, o.emb (y.2, 1)) f 0)
      ((vS.μ.restrict vS.𝓕).prod (vT.μ.restrict vT.𝓕))) ∧
    Tame ψ S X fun f => ∫ y : GA D S × GA D T, φ y.1 * u y.2 * omX (y.1, o.emb (y.2, 1)) f 0
      ∂((vS.μ.restrict vS.𝓕).prod (vT.μ.restrict vT.𝓕)) := by
  have := (GlobalTheory.MemberAdelicTop.locallyCompact_secondCountable_t2 D S).2.1
  have := (GlobalTheory.MemberAdelicTop.locallyCompact_secondCountable_t2 D T).2.1
  have := (GlobalTheory.MemberAdelicTop.locallyCompact_secondCountable_t2 D S).1
  have := (GlobalTheory.MemberAdelicTop.locallyCompact_secondCountable_t2 D T).1
  have := vS.haar
  have := vT.haar
  obtain ⟨C, a, hC⟩ := GlobalTheory.T.unitaryQuotientHeight_orthogonalSum_comparable D X T L o
  have hC0 : 0 ≤ C := by
    by_contra hneg
    push_neg at hneg
    have h1 := (hC 1).2
    have h2 := GlobalTheory.Grow.quotHeight_pos _ (o.emb ((1 : GA D T), 1))
    have h3 : 0 < quotHeight T (1 : GA D T) ^ a := pow_pos (GlobalTheory.Grow.quotHeight_pos _ _) a
    nlinarith
  have hemb : Continuous fun y : GA D S × GA D T => o.emb (y.2, 1) :=
    o.continuous_emb.comp (continuous_snd.prodMk continuous_const)
  have hint : ∀ k : ℕ, Integrable (fun y : GA D S × GA D T =>
      ‖φ y.1 * u y.2‖ * (quotHeight S y.1 * quotHeight X (o.emb (y.2, 1))) ^ k)
      ((vS.μ.restrict vS.𝓕).prod (vT.μ.restrict vT.𝓕)) := by
    intro k
    have h1 := integrable_norm_mul_pow vS hφ k
    have h2 := integrable_norm_mul_pow vT hu (a * k)
    have hp := (MeasureTheory.Integrable.mul_prod h1 h2).const_mul (C ^ k)
    refine hp.mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((((hφ.2.1.comp continuous_fst).mul (hu.2.1.comp continuous_snd)).norm).mul
        ((((GlobalTheory.Grow.continuous_quotHeight _).comp continuous_fst).mul ((GlobalTheory.Grow.continuous_quotHeight _).comp hemb)).pow k)).aestronglyMeasurable
    · have hS0 : 0 ≤ quotHeight S y.1 := (GlobalTheory.Grow.quotHeight_pos _ _).le
      have hX0 : 0 ≤ quotHeight X (o.emb (y.2, 1)) := (GlobalTheory.Grow.quotHeight_pos _ _).le
      have hle : quotHeight X (o.emb (y.2, 1)) ≤ C * quotHeight T y.2 ^ a := (hC y.2).2
      have hlin : quotHeight S y.1 * quotHeight X (o.emb (y.2, 1)) ≤ C * (quotHeight S y.1 * quotHeight T y.2 ^ a) := by
        nlinarith [mul_le_mul_of_nonneg_left hle hS0]
      have hpow : (quotHeight S y.1 * quotHeight X (o.emb (y.2, 1))) ^ k ≤
          C ^ k * (quotHeight S y.1 ^ k * quotHeight T y.2 ^ (a * k)) := by
        calc _ ≤ (C * (quotHeight S y.1 * quotHeight T y.2 ^ a)) ^ k := pow_le_pow_left₀ (mul_nonneg hS0 hX0) hlin k
          _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg hS0 hX0) k)), norm_mul]
      calc ‖φ y.1‖ * ‖u y.2‖ * (quotHeight S y.1 * quotHeight X (o.emb (y.2, 1))) ^ k
          ≤ ‖φ y.1‖ * ‖u y.2‖ * (C ^ k * (quotHeight S y.1 ^ k * quotHeight T y.2 ^ (a * k))) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = C ^ k * (‖φ y.1‖ * quotHeight S y.1 ^ k * (‖u y.2‖ * quotHeight T y.2 ^ (a * k))) := by ring
  exact GlobalTheory.T.weilKernelFunctional_superposition_isTame D ψ S X χS χX omX hX (GA D S × GA D T) ((vS.μ.restrict vS.𝓕).prod (vT.μ.restrict vT.𝓕))
    (fun y => φ y.1 * u y.2) (fun y => y.1) (fun y => o.emb (y.2, 1)) (fun _ => 0)
    ((hφ.2.1.comp continuous_fst).mul (hu.2.1.comp continuous_snd)).measurable continuous_fst hemb continuous_const hint
end GlobalTheory.LastSeesaw
