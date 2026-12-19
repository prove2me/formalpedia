-- Prove2me | solution 1 for GlobalTheory.ConeSmallMidJB.jrel_of_slices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T14:06:36.660377+00:00
-- url     : https://prove2.me/submissions/f792371e-3082-4ff5-9408-fdc1b08221d8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeMidsetIsotropicVectorStatement
import Definitions.hex_75.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorReductionTripleStatement
import Definitions.hex_e5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleFirstStatement
import Definitions.hex_0d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleSecondStatement
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralIdeleScalingStatement
import Definitions.hex_7a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIdelesHaarFirstStatement
import Definitions.hex_eb.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIdelesHaarSecondStatement
import Definitions.hex_3b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerPeriodCaseBFourth
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b2.hex_f2.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hpow
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_f6.hex_4a.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_mul_left
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_91.hex_52.Thm_GlobalTheory_BesselChar_StrictUp_mul_left
import Theorems.hex_c6.hex_eb.Thm_GlobalTheory_BigCell_e1
import Theorems.hex_6d.hex_a8.Thm_GlobalTheory_BigCell_e2
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_ConjPoint_IsConj_add
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_e4.hex_9d.Thm_GlobalTheory_EvTame_HasTameExp_add
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_ad.hex_4b.Thm_GlobalTheory_FunObj_GivenAdm_CongM_add
import Theorems.hex_e6.hex_80.Thm_GlobalTheory_FunObj_GivenAdm_CongM_mul_left
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_79.Thm_GlobalTheory_LocFrame_IsScaled_ne_zero
import Theorems.hex_73.hex_b1.Thm_GlobalTheory_LocLanglands_IsTateEps_ne_zero
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_1d.hex_b0.Thm_GlobalTheory_Mem_Th_AdmE_mul_left
import Theorems.hex_62.hex_12.Thm_GlobalTheory_NbVec_IntE_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_ce.hex_dc.Thm_GlobalTheory_ProdThetaConj_ConjPair_const_mul
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_51.hex_0f.Thm_GlobalTheory_ThK_PlaneCo_LatDec_Dec_add
import Theorems.hex_8b.hex_46.Thm_GlobalTheory_ThetaAlgebraic_Good_const_mul
import Theorems.hex_9a.hex_a2.Thm_GlobalTheory_ThetaConj_CjF_add
import Theorems.hex_d2.hex_28.Thm_GlobalTheory_ThetaFunctionalUnique_const_mul
import Theorems.hex_30.hex_10.Thm_GlobalTheory_TorFin_IsUni_isUnit
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_4e.hex_d5.Thm_GlobalTheory_UnitaryTrick_HasModel_add
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_6e.hex_49.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_add
import Theorems.hex_1b.hex_02.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallMidJB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ConeSmallMidJB
theorem _root_.solution {d d₁ e : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {W₂ : Spc F E e}
    {H' : Plane E d d₁} {H₂ : Plane E d₁ e} {emb : UA σ W₁.J → UA σ W.J} {w : UA σ W.J} {nn : AE F E → UA σ W.J}
    {T₁ : Set (UA σ W₁.J)} {κ : ℂ} {ν : @Measure (AE F E) (borel _)} {Gf : UA σ W.J → ℂ}
    {χ χ' : Chr F E} {z z' : ℂ}
    (hS : ∀ (r : (AE F E)ˣ) (φ : AE F E → ℂ), (Integrable (fun c => φ (r.1 * c)) ν ↔ Integrable φ ν) ∧
      ∫ c, φ (r.1 * c) ∂ν = ((absE F E r : ℝ) : ℂ)⁻¹ * ∫ c, φ c ∂ν)
    (hC : ∀ t m, IsLevi (W₁ := W₁) H' t 1 m → ∃ m₂ : UA σ W₁.J, IsLevi (W₁ := W₂) H₂ t 1 m₂ ∧
      ∀ (γ : UA σ W₁.J) c h, w * nn c * emb γ * (m * h) = emb m₂ * (w * nn ((t⁻¹ : (AE F E)ˣ).1 * c) * emb γ * h))
    (hG : ∀ (t t' : (AE F E)ˣ) (m m' : UA σ W₁.J), IsLevi (W₁ := W₂) H₂ t 1 m → IsLevi (W₁ := W₂) H₂ t' 1 m' → ∀ g,
        Gf (emb m' * (emb m * g)) - (χ' t' : ℂ) * ((absE F E t' : ℝ) : ℂ) ^ z' * Gf (emb m * g) -
        (χ t : ℂ) * ((absE F E t : ℝ) : ℂ) ^ z * Gf (emb m' * g) +
        (χ t : ℂ) * ((absE F E t : ℝ) : ℂ) ^ z * ((χ' t' : ℂ) * ((absE F E t' : ℝ) : ℂ) ^ z') * Gf g = 0)
    (hsum : ∀ h, Summable fun γ : T₁ => ‖∫ c, Gf (w * nn c * emb γ.1 * h) ∂ν‖)
    (hint : ∀ h (γ : T₁), Integrable (fun c => Gf (w * nn c * emb γ.1 * h)) ν) :
    GlobalTheory.ConeSmallMid.JRel (W := W) W₁ H' χ (z + 1) χ' (z' + 1)
      (fun h => κ * ∑' γ : T₁, ∫ c, Gf (w * nn c * emb γ.1 * h) ∂ν) := by
  intro t t' m m' hm hm' h
  obtain ⟨m₂, hm₂, hc⟩ := hC t m hm
  obtain ⟨m₂', hm₂', hc'⟩ := hC t' m' hm'
  have hsc : ∀ (u : (AE F E)ˣ) (ψ : AE F E → ℂ),
      ∫ c, ψ ((u⁻¹ : (AE F E)ˣ).1 * c) ∂ν = ((absE F E u : ℝ) : ℂ) * ∫ c, ψ c ∂ν := by
    intro u ψ
    rw [(hS u⁻¹ ψ).2, map_inv, NNReal.coe_inv, Complex.ofReal_inv, inv_inv]
  have hsi : ∀ (u : (AE F E)ˣ) (ψ : AE F E → ℂ), Integrable (fun c => ψ ((u⁻¹ : (AE F E)ˣ).1 * c)) ν → Integrable ψ ν :=
    fun u ψ hi => (hS u⁻¹ ψ).1.1 hi
  set A : ℂ := ((absE F E t : ℝ) : ℂ) with hAdef
  set A' : ℂ := ((absE F E t' : ℝ) : ℂ) with hA'def
  have hA0 : A ≠ 0 := by
    rw [hAdef]; exact_mod_cast ((Group.isUnit t).map (absE F E)).ne_zero
  have hA'0 : A' ≠ 0 := by
    rw [hA'def]; exact_mod_cast ((Group.isUnit t').map (absE F E)).ne_zero
  set P : ℂ := (χ t : ℂ) * A ^ z with hP
  set P' : ℂ := (χ' t' : ℂ) * A' ^ z' with hP'
  let I : UA σ W.J → T₁ → ℂ := fun k γ => ∫ c, Gf (w * nn c * emb γ.1 * k) ∂ν
  have eM : ∀ γ : T₁, I (m * h) γ = A * ∫ c, Gf (emb m₂ * (w * nn c * emb γ.1 * h)) ∂ν := by
    intro γ
    have e := hsc t (fun c => Gf (emb m₂ * (w * nn c * emb γ.1 * h)))
    rw [← e]
    exact integral_congr_ae (Filter.Eventually.of_forall fun c => congrArg Gf (hc γ.1 c h))
  have eM' : ∀ γ : T₁, I (m' * h) γ = A' * ∫ c, Gf (emb m₂' * (w * nn c * emb γ.1 * h)) ∂ν := by
    intro γ
    have e := hsc t' (fun c => Gf (emb m₂' * (w * nn c * emb γ.1 * h)))
    rw [← e]
    exact integral_congr_ae (Filter.Eventually.of_forall fun c => congrArg Gf (hc' γ.1 c h))
  have eMM : ∀ γ : T₁, I (m' * (m * h)) γ = A' * (A * ∫ c, Gf (emb m₂' * (emb m₂ * (w * nn c * emb γ.1 * h))) ∂ν) := by
    intro γ
    have e1 := hsc t' (fun c => Gf (emb m₂' * (w * nn c * emb γ.1 * (m * h))))
    have e2 := hsc t (fun c => Gf (emb m₂' * (emb m₂ * (w * nn c * emb γ.1 * h))))
    rw [← hAdef] at e2
    rw [← hA'def] at e1
    have e3 : ∫ c, Gf (emb m₂' * (emb m₂ * (w * nn ((t⁻¹ : (AE F E)ˣ).1 * c) * emb γ.1 * h))) ∂ν =
        ∫ c, Gf (emb m₂' * (w * nn c * emb γ.1 * (m * h))) ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun c => by
        show Gf (emb m₂' * (emb m₂ * (w * nn ((t⁻¹ : (AE F E)ˣ).1 * c) * emb γ.1 * h))) =
          Gf (emb m₂' * (w * nn c * emb γ.1 * (m * h)))
        rw [hc γ.1 c h])
    rw [← e2, e3, ← e1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun c => congrArg Gf (hc' γ.1 c (m * h)))
  have iB : ∀ γ : T₁, Integrable (fun c => Gf (emb m₂ * (w * nn c * emb γ.1 * h))) ν := fun γ =>
    hsi t _ ((hint (m * h) γ).congr (Filter.Eventually.of_forall fun c => congrArg Gf (hc γ.1 c h)))
  have iC : ∀ γ : T₁, Integrable (fun c => Gf (emb m₂' * (w * nn c * emb γ.1 * h))) ν := fun γ =>
    hsi t' _ ((hint (m' * h) γ).congr (Filter.Eventually.of_forall fun c => congrArg Gf (hc' γ.1 c h)))
  have hAint : ∀ γ : T₁, ∫ c, Gf (emb m₂' * (emb m₂ * (w * nn c * emb γ.1 * h))) ∂ν =
      P' * ∫ c, Gf (emb m₂ * (w * nn c * emb γ.1 * h)) ∂ν + P * ∫ c, Gf (emb m₂' * (w * nn c * emb γ.1 * h)) ∂ν -
        P * P' * I h γ := by
    intro γ
    have hf : (fun c => Gf (emb m₂' * (emb m₂ * (w * nn c * emb γ.1 * h)))) = fun c =>
        P' * Gf (emb m₂ * (w * nn c * emb γ.1 * h)) + P * Gf (emb m₂' * (w * nn c * emb γ.1 * h)) -
          P * P' * Gf (w * nn c * emb γ.1 * h) := by
      funext c
      linear_combination hG t t' m₂ m₂' hm₂ hm₂' (w * nn c * emb γ.1 * h)
    have i1 : Integrable (fun c => P' * Gf (emb m₂ * (w * nn c * emb γ.1 * h)) + P * Gf (emb m₂' * (w * nn c * emb γ.1 * h))) ν :=
      ((iB γ).const_mul P').add ((iC γ).const_mul P)
    rw [hf, integral_sub i1 ((hint h γ).const_mul _),
      integral_add ((iB γ).const_mul P') ((iC γ).const_mul P), integral_const_mul, integral_const_mul,
      integral_const_mul]
  have hpow : ∀ (x : ℂ) (y : ℂ), x ≠ 0 → x ^ (y + 1) = x ^ y * x := fun x y hx => by
    rw [Complex.cpow_add _ _ hx, Complex.cpow_one]
  have hγ : ∀ γ : T₁, I (m' * (m * h)) γ = ((χ' t' : ℂ) * A' ^ (z' + 1)) * I (m * h) γ +
      ((χ t : ℂ) * A ^ (z + 1)) * I (m' * h) γ - ((χ t : ℂ) * A ^ (z + 1)) * ((χ' t' : ℂ) * A' ^ (z' + 1)) * I h γ := by
    intro γ
    rw [eMM, eM, eM', hAint, hpow A z hA0, hpow A' z' hA'0, hP, hP']
    ring
  have hs : ∀ k, Summable (I k) := fun k => (hsum k).of_norm
  show κ * ∑' γ, I (m' * (m * h)) γ - _ * (κ * ∑' γ, I (m * h) γ) - _ * (κ * ∑' γ, I (m' * h) γ) +
    _ * (κ * ∑' γ, I h γ) = 0
  rw [tsum_congr hγ, Summable.tsum_sub (((hs _).mul_left _).add ((hs _).mul_left _)) ((hs _).mul_left _),
    Summable.tsum_add ((hs _).mul_left _) ((hs _).mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  ring
end GlobalTheory.ConeSmallMidJB
