-- Prove2me | solution 1 for GlobalTheory.UnipAvg.setLIntegral_average
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:59:59.896769+00:00
-- url     : https://prove2.me/submissions/de3367d3-15a4-4f33-9008-d4377a1f0977

import Mathlib
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne
import Theorems.hex_b8.hex_ce.Thm_GlobalTheory_UnipAvg_isMulRightInvariant_of_covolume_one
import Theorems.hex_8e.hex_8c.Thm_GlobalTheory_UnipAvg_isInvInvariant_of_covolume_one
import Theorems.hex_dc.hex_be.Thm_GlobalTheory_UnipAvg_tsum_setLIntegral_inv
import Theorems.hex_ba.hex_53.Thm_GlobalTheory_UnipAvg_lintegral_mul_tsum_weight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
open GlobalTheory GlobalTheory.UnipAvg
variable {G U : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [MeasurableInv U]
namespace GlobalTheory.UnipAvg
theorem _root_.solution (ι : U →* G) (hι : Function.Injective ι) (hιm : Measurable ι)
    (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] (ν : Measure U) [SigmaFinite ν] [ν.IsMulLeftInvariant]
    (Γ : Subgroup G) [Countable Γ] (U₀ : Subgroup U) (hle : ∀ b ∈ U₀, ι b ∈ Γ) (Γ₁ : Set G)
    (hcov : ∀ γ ∈ Γ, ∃ a ∈ Γ₁, ∃ b ∈ U₀, γ = a * ι b)
    (hconj : ∀ a ∈ Γ₁, ∃ c : U → U, MeasurePreserving c ν ν ∧ ∀ u, ι (c u) = a⁻¹ * ι u * a)
    {D : Set U} (hD : IsFundamentalDomain U₀ D ν) (hνD : ν D = 1)
    {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ)
    (F : G → ℝ≥0∞) (hF : Measurable F) (hinv : ∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) :
    ∫⁻ g in 𝓕, F g ∂μ = ∫⁻ g in 𝓕, ∫⁻ u in D, F (ι u * g) ∂ν ∂μ := by
  haveI : Countable U₀ := (show Function.Injective (fun b : U₀ => (⟨ι b, hle b b.2⟩ : Γ)) from
    fun b b' h => Subtype.ext (hι (congrArg Subtype.val h))).countable
  haveI := isMulRightInvariant_of_covolume_one ν U₀ hD hνD
  haveI := isInvInvariant_of_covolume_one ν U₀ hD hνD
  haveI : SMulInvariantMeasure Γ G μ := ⟨fun γ s _ => measure_preimage_mul μ (γ : G) s⟩
  have hconj' : ∀ γ ∈ Γ, ∃ c : U → U, MeasurePreserving c ν ν ∧ ∀ u, ι (c u) = γ⁻¹ * ι u * γ := by
    intro γ hγ
    obtain ⟨a, ha, b, -, rfl⟩ := hcov γ hγ
    obtain ⟨c, hcm, hc⟩ := hconj a ha
    refine ⟨fun u => b⁻¹ * c u * b,
      (measurePreserving_mul_right ν b).comp ((measurePreserving_mul_left ν b⁻¹).comp hcm), fun u => ?_⟩
    simp only [map_mul, map_inv, hc]; group
  obtain ⟨β, hβm, hβ⟩ : ∃ β : G → ℝ≥0∞, Measurable β ∧
      ∀ f : G → ℝ≥0∞, ∫⁻ g in 𝓕, f g ∂μ = ∫⁻ g, β g * f g ∂μ := by
    refine ⟨(toMeasurable μ 𝓕).indicator 1, measurable_one.indicator (measurableSet_toMeasurable μ 𝓕), fun f => ?_⟩
    rw [← restrict_congr_set h𝓕.nullMeasurableSet.toMeasurable_ae_eq,
      ← lintegral_indicator (measurableSet_toMeasurable μ 𝓕)]
    refine lintegral_congr fun g => ?_
    by_cases hg : g ∈ toMeasurable μ 𝓕 <;> simp [hg]
  have hA : ∀ w : G, ∫⁻ g in 𝓕, F (w * g) ∂μ = ∫⁻ g in 𝓕, F g * ∑' γ : Γ, β (w⁻¹ * γ * g) ∂μ := by
    intro w
    simp_rw [← ENNReal.tsum_mul_left]
    rw [lintegral_tsum (f := fun (γ : Γ) g => F g * β (w⁻¹ * γ * g))
      fun γ => (hF.mul (hβm.comp (measurable_const_mul _))).aemeasurable, hβ,
      ← lintegral_mul_left_eq_self _ w⁻¹, h𝓕.lintegral_eq_tsum'']
    refine tsum_congr fun γ => lintegral_congr fun g => ?_
    change β (w⁻¹ * (γ * g)) * F (w * (w⁻¹ * (γ * g))) = _
    rw [mul_inv_cancel_left, hinv _ γ.2, mul_comm, mul_assoc]
  have hm1 : Measurable fun p : G × U => ∑' γ : Γ, β ((ι p.2)⁻¹ * γ * p.1) :=
    Measurable.ennreal_tsum fun γ => hβm.comp (((hιm.comp measurable_snd).inv.mul_const _).mul measurable_fst)
  have hm2 : Measurable fun p : G × U => ∑' γ : Γ, β (γ * ι p.2 * p.1) :=
    Measurable.ennreal_tsum fun γ => hβm.comp (((hιm.comp measurable_snd).const_mul _).mul measurable_fst)
  symm
  calc ∫⁻ g in 𝓕, ∫⁻ u in D, F (ι u * g) ∂ν ∂μ = ∫⁻ u in D, ∫⁻ g in 𝓕, F (ι u * g) ∂μ ∂ν :=
        lintegral_lintegral_swap (hF.comp ((hιm.comp measurable_snd).mul measurable_fst)).aemeasurable
    _ = ∫⁻ u in D, ∫⁻ g in 𝓕, F g * ∑' γ : Γ, β ((ι u)⁻¹ * γ * g) ∂μ ∂ν := lintegral_congr fun u => hA _
    _ = ∫⁻ g in 𝓕, ∫⁻ u in D, F g * ∑' γ : Γ, β ((ι u)⁻¹ * γ * g) ∂ν ∂μ :=
        (lintegral_lintegral_swap ((hF.comp measurable_fst).mul hm1).aemeasurable).symm
    _ = ∫⁻ g in 𝓕, ∫⁻ u in D, F g * ∑' γ : Γ, β (γ * ι u * g) ∂ν ∂μ := by
        refine lintegral_congr fun g => ?_
        rw [lintegral_const_mul (F g) (f := fun u => ∑' γ : Γ, β ((ι u)⁻¹ * γ * g))
            (hm1.comp measurable_prodMk_left),
          lintegral_const_mul (F g) (f := fun u => ∑' γ : Γ, β (γ * ι u * g)) (hm2.comp measurable_prodMk_left),
          lintegral_tsum (f := fun (γ : Γ) u => β ((ι u)⁻¹ * γ * g))
            fun γ => (hβm.comp ((hιm.inv.mul_const _).mul_const _)).aemeasurable,
          lintegral_tsum (f := fun (γ : Γ) u => β (γ * ι u * g))
            fun γ => (hβm.comp ((hιm.const_mul _).mul_const _)).aemeasurable,
          tsum_setLIntegral_inv ι hι hιm ν Γ U₀ hle hD hconj' (fun x => β (x * g))
            (hβm.comp (measurable_mul_const g))]
    _ = ∫⁻ u in D, ∫⁻ g in 𝓕, F g * ∑' γ : Γ, β (γ * ι u * g) ∂μ ∂ν :=
        lintegral_lintegral_swap ((hF.comp measurable_fst).mul hm2).aemeasurable
    _ = ∫⁻ _u in D, ∫⁻ g in 𝓕, F g ∂μ ∂ν := by
        refine lintegral_congr fun u => ?_
        rw [hβ, hβ F, ← lintegral_mul_tsum_weight μ Γ h𝓕 hβm hβ (fun g => β g * F g) (hβm.mul hF) (ι u)]
        simp_rw [mul_assoc]
    _ = ∫⁻ g in 𝓕, F g ∂μ := by simp [hνD]
end GlobalTheory.UnipAvg
