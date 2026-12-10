-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelHt.height_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T12:20:24.190885+00:00
-- url     : https://prove2.me/submissions/69e85b39-9cbc-4fce-b39c-caa6cb0bdae7

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_21.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SiegelWeilLagrangianTermsAbsTsumLeHeightPoly
import Definitions.hex_4a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementActsOnFrameColumns
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementArchimedeanMatrixForm
import Definitions.hex_9d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetArchimedeanNormBound
import Definitions.hex_2f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelDomainReduction
import Definitions.hex_fe.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormSiegelBound
import Theorems.hex_87.hex_22.Thm_GlobalTheory_CompanionTheory_SiegelHt_exists_prod_le
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_AdelicU_height_inv
import Theorems.hex_0a.hex_07.Thm_GlobalTheory_AdelicU_height_mul_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_Doubling_absE_apply
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_Doubling_absE_inclR
import Theorems.hex_f7.hex_3d.Thm_GlobalTheory_Doubling_absEv_apply
import Theorems.hex_f4.hex_61.Thm_GlobalTheory_Doubling_absEw_eq_sq
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_07.hex_4f.Thm_GlobalTheory_SiegelHt_cone_low
import Theorems.hex_79.hex_96.Thm_GlobalTheory_SiegelTorusMat_archMat_torus
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a6.hex_f3.Thm_GlobalTheory_SmoothForms_HeightCoset_height_mul_le
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_bd.hex_c3.Thm_GlobalTheory_TorusHeight_height_torus_le
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT bc)
open IsDedekindDomain
open scoped TensorProduct NNReal ENNReal
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelHt
open GlobalTheory.Doubling (absE absE_apply absEw_eq_sq absEv_apply absE_inclR unitInf unitFin finite_mulSupport_absEv)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.SiegelHt
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∀ (K : Subgroup (GAd σ J)) (Ω : Set (GAd σ J)) (c : ℝ), IsCompact (K : Set (GAd σ J)) → IsCompact Ω → Ω ⊆ minParOne σ J X → 0 < c → ∃ (C : ℝ≥0) (A : ℕ), ∀ g ∈ siegelSet σ J X Y Ω c K, ∀ γ ∈ ratPts σ J, height σ J g ≤ C * height σ J (γ * g) ^ A := by
  intro F E _ _ _ _ _ σ hσ n J hJ r X Y hW K Ω c hK hΩ hΩ' hc
  have hcont : Continuous fun g : GAd σ J => (height σ J g : ℝ) :=
    NNReal.continuous_coe.comp ((GlobalTheory.Grow.continuous_heightGL F).comp continuous_subtype_val)
  obtain ⟨R₁, hR₁⟩ := (hΩ.image hcont).bddAbove
  obtain ⟨R₂, hR₂⟩ := (hK.image hcont).bddAbove
  obtain ⟨B, hB0, hB⟩ := exists_prod_le hσ hW hc
  have hc' : 0 < min 1 c ^ r := pow_pos (lt_min one_pos hc) _
  obtain ⟨Ch, Ah, hCh⟩ := @GlobalTheory.TorusHeight.height_torus_le F E _ _ _ _ _ σ hσ n J r X Y _ hc'
  have hR₂0 : 0 ≤ R₂ := by
    have h1 := hR₂ ⟨1, one_mem K, rfl⟩
    exact (NNReal.coe_nonneg _).trans h1
  set R₁' := max R₁ 0 with hR₁'
  set Ch' := max Ch 0 with hCh'
  have hR₁0 : 0 ≤ R₁' := le_max_right _ _
  have hCh0 : 0 ≤ Ch' := le_max_right _ _
  have hC0 : 0 ≤ R₁' * Ch' * B ^ Ah * R₂ ^ (r * Ah) * R₂ := by positivity
  refine ⟨(R₁' * Ch' * B ^ Ah * R₂ ^ (r * Ah) * R₂).toNNReal, r * Ah, ?_⟩
  rintro _ ⟨p, hp, t, ht, a, ha, k, hk, rfl⟩ γ hγ
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ hC0]
  set S : ℝ := (height σ J (γ * (p * a * k)) : ℝ) with hS
  have hS0 : 0 ≤ S := NNReal.coe_nonneg _
  have h1 : (height σ J a : ℝ) ≤ Ch * (1 + ∏ i, t i) ^ Ah :=
    hCh t (GlobalTheory.SiegelHt.cone_low hc ht) a ha.1
      (@GlobalTheory.SiegelTorusMat.archMat_torus F E _ _ _ _ _ σ hσ n J hJ r X Y hW t
        (fun i => hc'.trans_le (GlobalTheory.SiegelHt.cone_low hc ht i)) a ha)
  have hprod0 : 0 ≤ 1 + ∏ i, t i := add_nonneg zero_le_one (Finset.prod_nonneg fun i _ => (ht.1 i).le)
  have hpa : γ * p * a = γ * (p * a * k) * k⁻¹ := by group
  have hkb : (height σ J k : ℝ) ≤ R₂ := hR₂ ⟨k, hk, rfl⟩
  have hkib : (height σ J k⁻¹ : ℝ) ≤ R₂ := by rw [height_inv]; exact hkb
  have hpb : (height σ J p : ℝ) ≤ R₁' := (hR₁ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  have hQ : (height σ J (γ * p * a) : ℝ) ≤ S * R₂ := by
    rw [hpa]
    calc (height σ J (γ * (p * a * k) * k⁻¹) : ℝ) ≤ ((height σ J (γ * (p * a * k)) * height σ J k⁻¹ : ℝ≥0) : ℝ) := by
          exact_mod_cast height_mul_le σ J _ _
      _ ≤ S * R₂ := by rw [NNReal.coe_mul]; exact mul_le_mul_of_nonneg_left hkib hS0
  have h2 := hB p (hΩ' hp) t ht a ha γ hγ
  have h3 : 1 + ∏ i, t i ≤ B * (S * R₂) ^ r := h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (NNReal.coe_nonneg _) hQ r) hB0)
  have h4 : (height σ J a : ℝ) ≤ Ch' * (B * (S * R₂) ^ r) ^ Ah :=
    h1.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hprod0 h3 _) (pow_nonneg hprod0 _) hCh0)
  have h5 : (height σ J (p * a * k) : ℝ) ≤ (height σ J p : ℝ) * height σ J a * height σ J k := by
    exact_mod_cast (height_mul_le σ J _ _).trans (mul_le_mul' (height_mul_le σ J _ _) le_rfl)
  calc (height σ J (p * a * k) : ℝ) ≤ (height σ J p : ℝ) * height σ J a * height σ J k := h5
    _ ≤ R₁' * (Ch' * (B * (S * R₂) ^ r) ^ Ah) * R₂ :=
        mul_le_mul (mul_le_mul hpb h4 (NNReal.coe_nonneg _) hR₁0) hkb (NNReal.coe_nonneg _)
          (mul_nonneg hR₁0 ((NNReal.coe_nonneg _).trans h4))
    _ = R₁' * Ch' * B ^ Ah * R₂ ^ (r * Ah) * R₂ * S ^ (r * Ah) := by
      rw [mul_pow B, ← pow_mul, mul_pow S]; ring
end GlobalTheory.CompanionTheory.SiegelHt
