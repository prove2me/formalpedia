-- Prove2me | solution 1 for GlobalTheory.T.tendsto_integral_normalised_pow_smul_of_unique_peak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:09:38.761941+00:00
-- url     : https://prove2.me/submissions/2d384fba-197a-46bd-8e71-611620d5f8e3

import Mathlib
import Definitions.hex_ce.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoIntegralNormalisedPowPeak
import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Definitions.hex_d4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoIntegralNormalisedPowPeakStatement
import Theorems.hex_8f.hex_05.Thm_GlobalTheory_tendsto_integral_normalised_pow_peak


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X), IsProbabilityMeasure μ → ∀ (K : Set X) (x₀ : X) (f : X → ℝ), IsCompact K → μ Kᶜ = 0 → x₀ ∈ K → (∀ U : Set X, IsOpen U → x₀ ∈ U → 0 < μ U) → Continuous f → f x₀ = 1 → (∀ x ∈ K, 0 ≤ f x ∧ f x ≤ 1) → (∀ U ∈ 𝓝 x₀, ∃ δ < 1, ∀ x ∈ K, x ∉ U → f x ≤ δ) → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (F : X → E), ContinuousOn F K → Tendsto (fun m : ℕ => ∫ x, ((f x ^ m / ∫ y, f y ^ m ∂μ : ℝ) : ℂ) • F x ∂μ) atTop (𝓝 (F x₀)) := by
  first | exact @GlobalTheory.tendsto_integral_normalised_pow_peak | exact GlobalTheory.tendsto_integral_normalised_pow_peak | (intros; apply GlobalTheory.tendsto_integral_normalised_pow_peak <;> assumption)
end _root_.GlobalTheory.T
