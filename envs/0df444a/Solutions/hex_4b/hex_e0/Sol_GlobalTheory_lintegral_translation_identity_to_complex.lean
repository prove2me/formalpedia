-- Prove2me | solution 1 for GlobalTheory.lintegral_translation_identity_to_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:40:31.433481+00:00
-- url     : https://prove2.me/submissions/7bd6989d-76e8-44cf-9e6d-7f4272c81f32

import Mathlib
import Definitions.hex_df.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientIntegralEquivariantComplex
import Theorems.hex_73.hex_1b.Thm_GlobalTheory_product_bound_of_factor_bounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (G : Type) [Group G] (P : Subgroup G) (X : Type) [MeasurableSpace X] (μ : Measure X) (a : X → G) (δ : P → ℝ≥0),
    (∀ Φ : G → ℝ≥0∞, (∀ (p : P) (g : G), Φ ((p : G) * g) = (δ p : ℝ≥0∞) * Φ g) →
      (∀ g : G, AEMeasurable (fun x => Φ (a x * g)) μ) → ∀ g : G, ∫⁻ x, Φ (a x * g) ∂μ = ∫⁻ x, Φ (a x) ∂μ) →
    ∀ Ψ : G → ℂ, (∀ g : G, Integrable (fun x => Ψ (a x * g)) μ) → (∀ (p : P) (g : G), Ψ ((p : G) * g) = (δ p : ℂ) * Ψ g) →
    ∀ g : G, ∫ x, Ψ (a x * g) ∂μ = ∫ x, Ψ (a x) ∂μ := by
  intro G _ P X _ μ a δ H Ψ hint heq g
  have hint1 : Integrable (fun x => Ψ (a x)) μ := by simpa using hint 1
  have hre := integral_re (hint g)
  have hre1 := integral_re hint1
  have him := integral_im (hint g)
  have him1 := integral_im hint1
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hre hre1 him him1
  apply Complex.ext
  · rw [← hre, ← hre1]
    refine product_bound_of_factor_bounds P μ a δ H (fun y => (Ψ y).re) (fun y => ?_) (fun p y => ?_) g
    · simpa using (hint y).re
    · simp [heq]
  · rw [← him, ← him1]
    refine product_bound_of_factor_bounds P μ a δ H (fun y => (Ψ y).im) (fun y => ?_) (fun p y => ?_) g
    · simpa using (hint y).im
    · simp [heq]
end GlobalTheory
