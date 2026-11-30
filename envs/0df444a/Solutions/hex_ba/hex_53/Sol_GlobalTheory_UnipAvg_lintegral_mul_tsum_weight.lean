-- Prove2me | solution 1 for GlobalTheory.UnipAvg.lintegral_mul_tsum_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:18.783143+00:00
-- url     : https://prove2.me/submissions/21b2087a-1073-4a45-8161-fec8573da2d6

import Mathlib
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne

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
omit [MeasurableInv G]
namespace GlobalTheory.UnipAvg
theorem _root_.solution (μ : Measure G) [μ.IsMulLeftInvariant] (Γ : Subgroup G) [Countable Γ] {𝓕 : Set G}
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) {β : G → ℝ≥0∞} (hβm : Measurable β)
    (hβ : ∀ f : G → ℝ≥0∞, ∫⁻ g in 𝓕, f g ∂μ = ∫⁻ g, β g * f g ∂μ) (ρ : G → ℝ≥0∞) (hρ : Measurable ρ) (w : G) :
    ∫⁻ g, ρ g * ∑' γ : Γ, β (γ * w * g) ∂μ = ∫⁻ g, ρ g ∂μ := by
  haveI : SMulInvariantMeasure Γ G μ := ⟨fun γ s _ => measure_preimage_mul μ (γ : G) s⟩
  simp_rw [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum (f := fun (γ : Γ) g => ρ g * β (γ * w * g))
      fun γ => (hρ.mul (hβm.comp (measurable_const_mul _))).aemeasurable,
    ← lintegral_mul_left_eq_self ρ w⁻¹, h𝓕.lintegral_eq_tsum']
  refine tsum_congr fun γ => ?_
  rw [hβ, ← lintegral_mul_left_eq_self _ ((γ : G) * w)⁻¹]
  refine lintegral_congr fun g => ?_
  rw [mul_comm, mul_inv_cancel_left]
  congr 2
  change _ = w⁻¹ * (((γ⁻¹ : Γ) : G) * g)
  simp [mul_assoc]
end GlobalTheory.UnipAvg
