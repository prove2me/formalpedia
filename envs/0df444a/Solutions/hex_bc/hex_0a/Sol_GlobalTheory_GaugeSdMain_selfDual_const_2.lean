-- Prove2me | solution 2 for GlobalTheory.GaugeSdMain.selfDual_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:17:23.253352+00:00
-- url     : https://prove2.me/submissions/e0fc6e79-b54a-4cba-aaf9-b3ee52358874

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_e4.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNontrivialAdeleCharTrivialOnTotallyRealStatement
import Definitions.hex_23.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyRealStatement
import Definitions.hex_49.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VectorTupleProductMeasureTwoSidedActionStatement
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusProductFormulaTotallyReal
import Definitions.hex_8d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaHaarModulusCmFieldElementStatement
import Definitions.hex_60.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNormalizedLocalHaarSelfDualStatement
import Definitions.hex_40.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualHaarMeasureInfiniteAdelesStatement
import Definitions.hex_59.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualCompSelfAdjointStatement
import Definitions.hex_c3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualMeasuresFinitePlaceStatement
import Definitions.hex_84.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualMeasureGlobalConstRankOnly
import Theorems.hex_d4.hex_2b.Thm_GlobalTheory_GaugeSdMain_sdR_change
import Theorems.hex_c5.hex_f7.Thm_GlobalTheory_GaugeSdMain_herm_smul
import Theorems.hex_6c.hex_2c.Thm_GlobalTheory_GaugeSdMain_herm_one
import Theorems.hex_48.hex_b3.Thm_GlobalTheory_GaugeSdMain_tup_haar
import Theorems.hex_fb.hex_c8.Thm_GlobalTheory_GaugeSdMain_sdW_change
import Theorems.hex_a6.hex_3a.Thm_GlobalTheory_GaugeSdMain_psiInf_mul
import Theorems.hex_0e.hex_38.Thm_GlobalTheory_GaugeSdMain_psiV_mul
import Theorems.hex_aa.hex_42.Thm_GlobalTheory_GaugeSdMain_exists_smul_haar
import Theorems.hex_45.hex_ea.Thm_GlobalTheory_GaugeSdMain_sqrt_prod
import Theorems.hex_26.hex_bb.Thm_GlobalTheory_GaugeSdMain_final_prod
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_GaugeEx_modu_basic
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_GaugeEx_nice_ainf_fv
import Theorems.hex_d8.hex_75.Thm_GlobalTheory_GaugeProdFormula_prod_modu_eq_one
import Theorems.hex_21.hex_7b.Thm_GlobalTheory_T_eventually_normalizedLocalHaar_selfDual
import Theorems.hex_88.hex_e7.Thm_GlobalTheory_T_existsUnique_selfDual_haar_measure_infinite_adeles
import Theorems.hex_c9.hex_63.Thm_GlobalTheory_T_existsUnique_selfDual_measures_finitePlace
import Theorems.hex_83.hex_53.Thm_GlobalTheory_T_exists_ne_zero_adele_char_eq_comp_mul_totally_real
import Theorems.hex_87.hex_bd.Thm_GlobalTheory_T_exists_nontrivial_adeleChar_trivial_on_totallyReal
import Theorems.hex_32.hex_f7.Thm_GlobalTheory_T_product_formula_haarModulus_cmField_element
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeSdMain
namespace GlobalTheory.GaugeSdMain
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (s : StdMeas b) (M : ℕ), ∃ κ : ℝ≥0, κ ≠ 0 ∧ ∀ (ψ : AddChar (AF F) ℂ) (J : Matrix (Fin M) (Fin M) E), IsCharAF F ψ → IsHermND σ J → ∀ (μi : Measure (Fin 1 → Fin M → Ainf F ⊗[F] E)) (νi : Measure (Ainf F)) (μv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)) (νv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v)), SdW F E σ M J (Ainf F) (psiInf F ψ) 1 μi → SdR (Ainf F) (psiInf F ψ) νi → (∀ v, SdW F E σ M J (Fv F v) (psiV F ψ v) 1 (μv v)) → (∀ v, SdR (Fv F v) (psiV F ψ v) (νv v)) → ∃ (ri ti : ℝ≥0) (r t : HeightOneSpectrum (𝓞 F) → ℝ≥0), μi = ri • tupMeas s.lamI 1 M ∧ νi = ti • s.nuI ∧ (∀ v, μv v = r v • tupMeas (s.lamV v) 1 M) ∧ (∀ v, νv v = t v • s.nuV v) ∧ ri ≠ 0 ∧ ti ≠ 0 ∧ (∀ v, r v ≠ 0) ∧ (∀ v, t v ≠ 0) ∧ (Function.mulSupport fun v => r v / t v).Finite ∧ ri / ti * ∏ᶠ v, r v / t v = κ := by
  intro F E _ _ _ _ _ σ hCM d b s M
  haveI : IsTotallyReal F := hCM.1
  obtain ⟨ψ0, hψ0⟩ := GlobalTheory.T.exists_nontrivial_adeleChar_trivial_on_totallyReal F
  have h1 := herm_one σ M
  obtain ⟨⟨ν0i, hν0i, -⟩, hWi⟩ := GlobalTheory.T.existsUnique_selfDual_haar_measure_infinite_adeles F E σ hCM ψ0 hψ0
  obtain ⟨μ0i, hμ0i, -⟩ := hWi M 1 h1
  obtain ⟨ri, hri, eri, -⟩ := exists_smul_haar μ0i _ hμ0i.1 (tup_haar s.lamI s.haar_lamI 1 M)
  obtain ⟨ti, hti, eti, -⟩ := exists_smul_haar ν0i _ hν0i.1 s.haar_nuI
  have hr : ∀ v : HeightOneSpectrum (𝓞 F), ∃ c : ℝ≥0, c ≠ 0 ∧
      SdW F E σ M 1 (Fv F v) (psiV F ψ0 v) 1 (c • tupMeas (s.lamV v) 1 M) ∧
      (SdW F E σ M 1 (Fv F v) (psiV F ψ0 v) 1 (tupMeas (s.lamV v) 1 M) → c = 1) := by
    intro v
    obtain ⟨μ, hμ, hu⟩ := (GlobalTheory.T.existsUnique_selfDual_measures_finitePlace F E σ hCM ψ0 hψ0 v).2 M 1 h1
    obtain ⟨c, hc, ec, h⟩ := exists_smul_haar μ _ hμ.1 (tup_haar (s.lamV v) (s.haar_lamV v) 1 M)
    exact ⟨c, hc, ec ▸ hμ, fun h' => h (hu _ h').symm⟩
  have ht : ∀ v : HeightOneSpectrum (𝓞 F), ∃ c : ℝ≥0, c ≠ 0 ∧
      SdR (Fv F v) (psiV F ψ0 v) (c • s.nuV v) ∧ (SdR (Fv F v) (psiV F ψ0 v) (s.nuV v) → c = 1) := by
    intro v
    obtain ⟨μ, hμ, hu⟩ := (GlobalTheory.T.existsUnique_selfDual_measures_finitePlace F E σ hCM ψ0 hψ0 v).1
    obtain ⟨c, hc, ec, h⟩ := exists_smul_haar μ _ hμ.1 (s.haar_nuV v)
    exact ⟨c, hc, ec ▸ hμ, fun h' => h (hu _ h').symm⟩
  choose r hr0 hrs hr1 using hr
  choose t ht0 hts ht1 using ht
  rw [eri] at hμ0i
  rw [eti] at hν0i
  have hfin : (Function.mulSupport fun v => r v / t v).Finite := by
    have := Filter.eventually_cofinite.1 (GlobalTheory.T.eventually_normalizedLocalHaar_selfDual F E σ hCM d b s ψ0 hψ0 M 1 h1)
    refine this.subset fun v hv h => hv ?_
    show r v / t v = 1
    rw [hr1 v h.2, ht1 v h.1, div_one]
  refine ⟨ri / ti * ∏ᶠ v, r v / t v, mul_ne_zero (div_ne_zero hri hti) ?_, ?_⟩
  · exact finprod_induction (fun x : ℝ≥0 => x ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
      fun v => div_ne_zero (hr0 v) (ht0 v)
  intro ψ J hψ hJ μi νi μv νv hμi hνi hμv hνv
  obtain ⟨a, ha, hψa⟩ := GlobalTheory.T.exists_ne_zero_adele_char_eq_comp_mul_totally_real F ψ0 ψ hψ0 hψ
  have hJ' := herm_smul σ J hJ a ha
  obtain ⟨hNi, hNv⟩ := GlobalTheory.GaugeEx.nice_ainf_fv F
  obtain ⟨hB, hB1⟩ := GlobalTheory.GaugeProdFormula.prod_modu_eq_one F a ha
  obtain ⟨hA, hA1⟩ := GlobalTheory.T.product_formula_haarModulus_cmField_element F E σ hCM _ hJ'.2
  obtain ⟨hB', hB1'⟩ := sqrt_prod _ _ hB hB1
  obtain ⟨hA', hA1'⟩ := sqrt_prod _ _ hA hA1
  obtain ⟨hf, he⟩ := final_prod _ _ r t _ _ ri ti hA' hB' hfin hA1' hB1'
  refine ⟨_, _, _, _, ?_, ?_, fun v => ?_, fun v => ?_, ?_, ?_, fun v => ?_, fun v => ?_, hf, he⟩
  · rw [mul_smul]
    exact ((GlobalTheory.T.existsUnique_selfDual_haar_measure_infinite_adeles F E σ hCM ψ hψ).2 M J hJ).unique hμi
      (sdW_change F E σ _ hNi _ _ a ha (psiInf_mul F ψ0 ψ a hψa) M J hJ _ s.haar_lamI ri hμ0i)
  · rw [mul_smul]
    exact (GlobalTheory.T.existsUnique_selfDual_haar_measure_infinite_adeles F E σ hCM ψ hψ).1.unique hνi
      (sdR_change _ _ _ _ ((Ne.isUnit ha).map _) (psiInf_mul F ψ0 ψ a hψa) _ hν0i)
  · rw [mul_smul]
    exact ((GlobalTheory.T.existsUnique_selfDual_measures_finitePlace F E σ hCM ψ hψ v).2 M J hJ).unique (hμv v)
      (sdW_change F E σ _ (hNv v) _ _ a ha (psiV_mul F ψ0 ψ a hψa v) M J hJ _ (s.haar_lamV v) _ (hrs v))
  · rw [mul_smul]
    exact (GlobalTheory.T.existsUnique_selfDual_measures_finitePlace F E σ hCM ψ hψ v).1.unique (hνv v)
      (sdR_change _ _ _ _ ((Ne.isUnit ha).map _) (psiV_mul F ψ0 ψ a hψa v) _ (hts v))
  · exact mul_ne_zero (left_ne_zero_of_mul_eq_one hA1') hri
  · exact mul_ne_zero (left_ne_zero_of_mul_eq_one hB1') hti
  · refine mul_ne_zero ?_ (hr0 v)
    rw [Ne, NNReal.sqrt_eq_zero]
    exact (((GlobalTheory.GaugeEx.modu_basic _).1 _ ((Ne.isUnit hJ'.2).map _)).1).ne'
  · refine mul_ne_zero ?_ (ht0 v)
    rw [Ne, NNReal.sqrt_eq_zero]
    exact (((GlobalTheory.GaugeEx.modu_basic _).1 _ ((Ne.isUnit ha).map _)).1).ne'
end GlobalTheory.GaugeSdMain
