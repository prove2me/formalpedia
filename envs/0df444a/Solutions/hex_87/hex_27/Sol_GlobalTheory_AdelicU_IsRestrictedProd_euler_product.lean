-- Prove2me | solution 1 for GlobalTheory.AdelicU.IsRestrictedProd.euler_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:17:04.011811+00:00
-- url     : https://prove2.me/submissions/e61cef9a-1917-4ee8-8008-7512a97fcfe6

import Mathlib
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Theorems.hex_40.hex_7e.Thm_GlobalTheory_RestrMeas_IsCylProd_setLIntegral_tensor
import Theorems.hex_9d.hex_d0.Thm_GlobalTheory_RestrMeas_IsCylProd_lintegral_tensor
import Theorems.hex_0d.hex_7d.Thm_GlobalTheory_RestrMeas_IsCylProd_lintegral_tensor_indicator
import Theorems.hex_3c.hex_4c.Thm_GlobalTheory_RestrMeas_IsCylProd_setIntegral_tensor
import Theorems.hex_31.hex_c3.Thm_GlobalTheory_RestrMeas_IsCylProd_integral_tensor_indicator
import Theorems.hex_61.hex_ce.Thm_GlobalTheory_RestrMeas_IsCylProd_integrable_tensor
import Theorems.hex_70.hex_1e.Thm_GlobalTheory_RestrMeas_IsCylProd_tendsto_integral_tensor
import Theorems.hex_7f.hex_de.Thm_GlobalTheory_RestrMeas_multipliable_integral
import Theorems.hex_8d.hex_11.Thm_GlobalTheory_RestrMeas_IsCylProd_integral_tensor_eq_tprod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_44.hex_80.Thm_GlobalTheory_AdelicU_IsRestrictedProd_haar_arch
import Theorems.hex_38.hex_65.Thm_GlobalTheory_AdelicU_IsRestrictedProd_haar_loc
import Theorems.hex_42.hex_eb.Thm_GlobalTheory_AdelicU_continuous_projArch
import Theorems.hex_e9.hex_c3.Thm_GlobalTheory_AdelicU_eventually_proj_mem_stabLoc
import Theorems.hex_6c.hex_c5.Thm_GlobalTheory_AdelicU_isOpen_stabLoc
import Theorems.hex_97.hex_0d.Thm_GlobalTheory_AdelicUnitaryTop_countable_heightOneSpectrum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.AdelicU
open NumberField IsDedekindDomain GlobalTheory.RestrMeas
namespace GlobalTheory.AdelicU
namespace IsRestrictedProd
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
    [Submodule.IsLattice E L] {μa : ∀ w, Measure (GArch σ J w)} {μf : ∀ v, Measure (GLoc σ J v)}
    {μ : Measure (GAd σ J)} (h : IsRestrictedProd σ J L μa μf μ) (S₀ : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S₀, μf v (stabLoc σ J L v) = 1) :
    (∀ (fa : ∀ w, GArch σ J w → ℂ) (ff : ∀ v, GLoc σ J v → ℂ), (∀ w, Integrable (fa w) (μa w)) →
      ((∀ v ∉ S₀, ∀ y ∈ stabLoc σ J L v, ff v y = 1) →
        ∀ S : Finset (HeightOneSpectrum (𝓞 F)), S₀ ⊆ S → (∀ v ∈ S, Integrable (ff v) (μf v)) →
          IntegrableOn (fun g => (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g))
            {g | ∀ v ∉ S, proj σ J v g ∈ stabLoc σ J L v} μ ∧
          ∫ g in {g | ∀ v ∉ S, proj σ J v g ∈ stabLoc σ J L v},
              (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ =
            (∏ w, ∫ y, fa w y ∂μa w) * ∏ v ∈ S, ∫ y, ff v y ∂μf v) ∧
      ((∀ v ∉ S₀, ff v = (stabLoc σ J L v : Set (GLoc σ J v)).indicator 1) →
        (∀ v ∈ S₀, Integrable (ff v) (μf v)) →
          Integrable (fun g => (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g)) μ ∧
          ∫ g, (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ =
            (∏ w, ∫ y, fa w y ∂μa w) * ∏ v ∈ S₀, ∫ y, ff v y ∂μf v) ∧
      ((∀ v ∉ S₀, ∀ y ∈ stabLoc σ J L v, ff v y = 1) → (∀ v, Integrable (ff v) (μf v)) →
        (∃ C : ℝ, ∀ S : Finset (HeightOneSpectrum (𝓞 F)), S₀ ⊆ S → ∏ v ∈ S, ∫ y, ‖ff v y‖ ∂μf v ≤ C) →
          Integrable (fun g => (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g)) μ ∧
          Tendsto (fun S : Finset (HeightOneSpectrum (𝓞 F)) =>
              (∏ w, ∫ y, fa w y ∂μa w) * ∏ v ∈ S, ∫ y, ff v y ∂μf v) atTop
            (𝓝 (∫ g, (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ)) ∧
          (Multipliable fun v => ∫ y, ff v y ∂μf v) ∧
          ∫ g, (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ =
            (∏ w, ∫ y, fa w y ∂μa w) * ∏' v, ∫ y, ff v y ∂μf v)) ∧
    ∀ (fa : ∀ w, GArch σ J w → ℝ≥0∞) (ff : ∀ v, GLoc σ J v → ℝ≥0∞), (∀ w, AEMeasurable (fa w) (μa w)) →
      ((∀ v ∉ S₀, ∀ y ∈ stabLoc σ J L v, ff v y = 1) →
        ∀ S : Finset (HeightOneSpectrum (𝓞 F)), S₀ ⊆ S → (∀ v ∈ S, AEMeasurable (ff v) (μf v)) →
          ∫⁻ g in {g | ∀ v ∉ S, proj σ J v g ∈ stabLoc σ J L v},
              (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ =
            (∏ w, ∫⁻ y, fa w y ∂μa w) * ∏ v ∈ S, ∫⁻ y, ff v y ∂μf v) ∧
      ((∀ v ∉ S₀, ff v = (stabLoc σ J L v : Set (GLoc σ J v)).indicator 1) →
        (∀ v ∈ S₀, AEMeasurable (ff v) (μf v)) →
          ∫⁻ g, (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ =
            (∏ w, ∫⁻ y, fa w y ∂μa w) * ∏ v ∈ S₀, ∫⁻ y, ff v y ∂μf v) ∧
      ((∀ v ∉ S₀, ∀ y ∈ stabLoc σ J L v, ff v y = 1) → (∀ v, AEMeasurable (ff v) (μf v)) →
          ∫⁻ g, (∏ w, fa w (projArch σ J w g)) * ∏ᶠ v, ff v (proj σ J v g) ∂μ =
            ⨆ (S : Finset (HeightOneSpectrum (𝓞 F))) (_ : S₀ ⊆ S),
              (∏ w, ∫⁻ y, fa w y ∂μa w) * ∏ v ∈ S, ∫⁻ y, ff v y ∂μf v) := by
  have := h.haar_arch
  have := h.haar_loc
  have := GlobalTheory.AdelicUnitaryTop.countable_heightOneSpectrum F
  have hc := h.isCylProd
  have ha := fun w => (continuous_projArch σ J w).measurable
  have hf := fun v => (continuous_proj σ J v).measurable
  have hK := fun v => (isOpen_stabLoc σ J L v).measurableSet
  have hX := eventually_proj_mem_stabLoc σ J L
  refine ⟨fun fa ff hfa => ⟨fun h1 S hs hff => ?_, fun h1 hff => hc.integral_tensor_indicator ha hf hK hX hS h1 hfa hff,
    fun h1 hff ⟨C, hC⟩ => ?_⟩, fun fa ff hfa => ⟨fun h1 S hs hff => ?_,
    fun h1 hff => hc.lintegral_tensor_indicator ha hf hK hX hS h1 hfa hff,
    fun h1 hff => hc.lintegral_tensor ha hf hK hX hS h1 hfa hff⟩⟩
  · exact hc.setIntegral_tensor ha hf hK (fun v hv => hS v fun h' => hv (hs h'))
      (fun v hv => h1 v fun h' => hv (hs h')) hfa hff
  · have hi := hc.integrable_tensor ha hf hK hX hS h1 hfa hff hC
    exact ⟨hi, hc.tendsto_integral_tensor ha hf hK hX hS h1 hfa hff hi, multipliable_integral hK hS h1 hff hC,
      hc.integral_tensor_eq_tprod ha hf hK hX hS h1 hfa hff hC⟩
  · exact hc.setLIntegral_tensor ha hf hK (fun v hv => hS v fun h' => hv (hs h'))
      (fun v hv => h1 v fun h' => hv (hs h')) hfa hff
end IsRestrictedProd
end GlobalTheory.AdelicU
