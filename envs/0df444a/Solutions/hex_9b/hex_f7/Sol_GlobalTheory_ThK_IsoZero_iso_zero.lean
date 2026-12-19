-- Prove2me | solution 1 for GlobalTheory.ThK.IsoZero.iso_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T12:53:00.618727+00:00
-- url     : https://prove2.me/submissions/ae288d8d-c866-4015-a269-11d1af4533a7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_13.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionPairStatement
import Definitions.hex_39.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationNonvanishing
import Theorems.hex_4a.hex_82.Thm_GlobalTheory_ThK_IsoZero_rho_rho
import Theorems.hex_69.hex_45.Thm_GlobalTheory_ThK_IsoZero_symp_iso
import Theorems.hex_65.hex_a5.Thm_GlobalTheory_ThK_IsoZero_decompA
import Theorems.hex_23.hex_25.Thm_GlobalTheory_ThK_IsoZero_fA_incM_mulVec_incV_eq_zero
import Theorems.hex_a0.hex_7e.Thm_GlobalTheory_ThK_IsoZero_vmv_mul_transpose
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_ThK_IsoZero_vmv_add
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_ThK_IsoZero_vmv_smul_right
import Theorems.hex_ed.hex_0a.Thm_GlobalTheory_ThK_IsoZero_vmv_mulVec
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ec.hex_47.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_inv
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_9e.hex_70.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_skew
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_41.hex_66.Thm_Formalism_MainNotions_BridgeLemma_LocGen_inv
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_AdaptedPlaneBasis_sigma_sigma
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_ff.hex_33.Thm_GlobalTheory_CharVal_MaxV_inv
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_CoinvIrr_std
import Theorems.hex_1c.hex_16.Thm_GlobalTheory_DoubleCosetComm_InDC_inv
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_28.hex_31.Thm_GlobalTheory_HeisSchA_rho_mem_schA
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_07.hex_21.Thm_GlobalTheory_IsoOrthLoc_sigma_sigma
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_bd.hex_09.Thm_GlobalTheory_LFun_ConjParam_inv_mem
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_21.hex_64.Thm_GlobalTheory_LeviTorusExists_sigma_sigma
import Theorems.hex_83.hex_81.Thm_GlobalTheory_LeviTorus_vmv_mulVec
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_19.hex_31.Thm_GlobalTheory_RatWeilOp_IsOp_maps
import Theorems.hex_59.hex_ab.Thm_GlobalTheory_RealWeil_rho_rho
import Theorems.hex_f8.hex_04.Thm_GlobalTheory_RootEx_Radical_Uni_inv
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_7b.hex_d4.Thm_GlobalTheory_SiegelIsotr_sigma_sigma
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_StepLaw_ResAt_inv
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_StepLaw_UnrOff_inv
import Theorems.hex_57.hex_17.Thm_GlobalTheory_T_eigen_intertwiner_restriction_pair
import Theorems.hex_6c.hex_d1.Thm_GlobalTheory_ThK_TorusCentre_mat_mul
import Theorems.hex_6b.hex_df.Thm_GlobalTheory_ThK_TorusCentre_mat_one
import Theorems.hex_8e.hex_75.Thm_GlobalTheory_ThK_TorusCentre_sigma_sigma
import Theorems.hex_b0.hex_8a.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_add_left
import Theorems.hex_ab.hex_70.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_incV
import Theorems.hex_0d.hex_25.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_mulVec
import Theorems.hex_bd.hex_ee.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_smul_left
import Theorems.hex_97.hex_d0.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_swap
import Theorems.hex_52.hex_7b.Thm_GlobalTheory_ThK_UnipDom_Inverse_mem_unipSet
import Theorems.hex_e8.hex_71.Thm_GlobalTheory_ThK_UnipDom_Inverse_sigma_sigma
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_FinWeilO_IsLatRep_Heisenberg__2f799c0405e1
import Theorems.hex_38.hex_e4.Thm_P2M_GlobalTheory_RatWeilOp_IsOp_Heisenberg__e8dced902021
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_1d.hex_e0.Thm_PI_PolynomialProperness_TauN_vmv_mulVec
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IsoZero
open GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.IsoZero
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (W₁ : Spc F E d₁) (M : Model σ X W) (M₁ : Model σ X W₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ),
    H'.IsAdapted σ B W W₁ i₀ i₁ → M₁.IsGood B.ψ → ∀ (e₀ : Fn F n d →ₗ[ℂ] Fn F n d₁), IsEv B M M₁ 1 H'.ι (iso0 n H') e₀ →
    ∀ (n₁ : ℕ) (X₁ : Spc F E n₁) (H : Plane E n n₁) (j₀ j₁ : ℕ) (M₂ : Model σ X₁ W₁), H.IsAdapted σ B X X₁ j₀ j₁ → M₂.IsGood B.ψ → ∀ e' : Fn F n d₁ →ₗ[ℂ] Fn F n₁ d₁, IsEv B M₁ M₂ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e' → ∀ (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ u ∈ unip σ W H', ∀ Ψ ∈ schA F (Fin n × Fin d),
      e' (e₀ (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (incV F H'.y)) (om (1, u) Ψ))) =
        e' (e₀ (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (incV F H'.y)) Ψ)) := by
  intro hKP F E _ _ _ _ _ σ B n d d₁ X W W₁ M M₁ H' i₀ i₁ hH' hM₁ e₀ he₀ n₁ X₁ H j₀ j₁ M₂ hH hM₂ e' he'
    χX χW om r s r' s' hP u hu Ψ hΨ
  have hstd : IsStd B.ψ := hP.base.std
  have hσ : ∀ e, σ (σ e) = e := sigma_sigma hP.base.cm
  have hsch : ∀ γ, ∀ Φ ∈ schA F (Fin n × Fin d), M.co.rho B.ψ γ Φ ∈ schA F (Fin n × Fin d) :=
    fun γ Φ hΦ => GlobalTheory.HeisSchA.rho_mem_schA M B.ψ hstd γ Φ hΦ

  obtain ⟨η, β, α, hv⟩ := decompA hP.skew hH' (mat u⁻¹ *ᵥ incV F H'.y)
  have hxinv : mat u⁻¹ *ᵥ incV F H'.x = incV F H'.x := (mem_unipSet (Subgroup.inv_mem _ hu)).1
  have hxx : fA σ W.J (incV F H'.x) (incV F H'.x) = 0 := by rw [fA_incV, hH'.xx, map_zero]
  have hyx : fA σ W.J (incV F H'.y) (incV F H'.x) = -1 := by
    rw [fA_swap hσ hP.skew.skew, fA_incV, hH'.xy, map_one, map_one]
  have hα : α = 1 := by
    have key := fA_mulVec σ W.J u⁻¹ (incV F H'.y) (incV F H'.x)
    rw [hxinv, hv, fA_add_left, fA_add_left, fA_smul_left, fA_smul_left, fA_incM_mulVec_incV_eq_zero hH', hxx, hyx] at key
    linear_combination -key
  have ha' : mat u⁻¹ *ᵥ incV F H'.y = β • incV F H'.x + incM F H'.ι *ᵥ η + incV F H'.y := by
    rw [hv, hα, one_smul]; abel

  have hrho : ∀ (p q : Fin d → AE F E) (φ : Fn F n d),
      M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) p) (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) q) φ) =
        M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (p + q)) φ := fun p q φ => by
    rw [rho_rho M.co B.ψ _ _ (symp_iso σ X.J W.J H.x hH.xx p q), vmv_add]

  have himpl := (IsUWeilPair.isUSplitting hP.weil).impl ((1 : UA σ X.J), u)
    (Matrix.vecMulVec (incV F H.x) (mat u⁻¹ *ᵥ incV F H'.y)) Ψ hΨ
  have hact : actAB (cA σ) ((1 : UA σ X.J), u) (Matrix.vecMulVec (incV F H.x) (mat u⁻¹ *ᵥ incV F H'.y)) =
      Matrix.vecMulVec (incV F H.x) (incV F H'.y) := by
    show (1 : Matrix (Fin n) (Fin n) (AE F E)) * _ * (mat u)ᵀ = _
    rw [Matrix.one_mul, vmv_mul_transpose, Matrix.mulVec_mulVec, ← GlobalTheory.ThK.UnipDom.Inverse.mat_mul, mul_inv_cancel,
      GlobalTheory.ThK.UnipDom.Inverse.mat_one, Matrix.one_mulVec]
  rw [hact] at himpl
  have hI : incM F (1 : Matrix (Fin n) (Fin n) E) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have hΨA := hsch (Matrix.vecMulVec (incV F H.x) (incV F H'.y)) Ψ hΨ
  have hΨB := hsch (Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ η)) _ hΨA
  calc e' (e₀ (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (incV F H'.y)) (om (1, u) Ψ)))
      = e' (e₀ (om (1, u) (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (mat u⁻¹ *ᵥ incV F H'.y)) Ψ))) := by
        rw [himpl]
    _ = e' (e₀ (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (mat u⁻¹ *ᵥ incV F H'.y)) Ψ)) := by
        rw [GlobalTheory.T.eigen_intertwiner_restriction_pair hKP F E σ B n d d₁ X W W₁ M M₁ H' i₀ i₁ hH' hM₁ e₀ he₀ χX χW om r s r' s' hP u hu _
          (hsch _ Ψ hΨ)]
    _ = e' (e₀ (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (β • incV F H'.x))
          (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ η))
            (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (incV F H'.y)) Ψ)))) := by
        rw [hrho, hrho, ha']
    _ = e' (e₀ (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ η))
          (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (incV F H'.y)) Ψ))) := by
        rw [he₀.inv _ ⟨β • incV F H.x, vmv_smul_right _ _ _⟩ _ hΨB]
    _ = e' (M₁.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) η)
          (e₀ (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (incV F H'.y)) Ψ))) := by
        rw [← he₀.Heisenberg₂ _ _ hΨA, hI, Matrix.one_mul, ← vmv_mulVec]
    _ = e' (e₀ (M.co.rho B.ψ (Matrix.vecMulVec (incV F H.x) (incV F H'.y)) Ψ)) :=
        he'.inv _ ⟨η, rfl⟩ _ (he₀.maps _ hΨA)
end GlobalTheory.ThK.IsoZero
