-- Prove2me | solution 1 for GlobalTheory.product_bound_of_factor_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:30:14.965373+00:00
-- url     : https://prove2.me/submissions/e816ba73-6736-42c2-8df3-2c5176e6400d

import Mathlib
import Definitions.hex_df.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientIntegralEquivariantComplex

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
theorem _root_.solution {G : Type} [Group G] (P : Subgroup G) {X : Type} [MeasurableSpace X] (μ : Measure X) (a : X → G) (δ : P → ℝ≥0)
    (H : ∀ Φ : G → ℝ≥0∞, (∀ (p : P) (g : G), Φ ((p : G) * g) = (δ p : ℝ≥0∞) * Φ g) →
      (∀ g : G, AEMeasurable (fun x => Φ (a x * g)) μ) → ∀ g : G, ∫⁻ x, Φ (a x * g) ∂μ = ∫⁻ x, Φ (a x) ∂μ)
    (f : G → ℝ) (hint : ∀ g : G, Integrable (fun x => f (a x * g)) μ)
    (heq : ∀ (p : P) (g : G), f ((p : G) * g) = (δ p : ℝ) * f g) (g : G) :
    ∫ x, f (a x * g) ∂μ = ∫ x, f (a x) ∂μ := by
  have key : ∀ h : G → ℝ, (∀ (p : P) (g : G), h ((p : G) * g) = (δ p : ℝ) * h g) →
      (∀ g, AEMeasurable (fun x => h (a x * g)) μ) →
      ∫⁻ x, ENNReal.ofReal (h (a x * g)) ∂μ = ∫⁻ x, ENNReal.ofReal (h (a x)) ∂μ := by
    intro h hh hm
    exact H (fun y => ENNReal.ofReal (h y)) (fun p y => by
      simp only [hh, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal])
      (fun y => (hm y).ennreal_ofReal) g
  have h1 := key f heq (fun y => (hint y).aestronglyMeasurable.aemeasurable)
  have h2 := key (fun y => - f y) (fun p y => by simp [heq])
    (fun y => (hint y).aestronglyMeasurable.aemeasurable.neg)
  have hint1 : Integrable (fun x => f (a x)) μ := by simpa using hint 1
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint g),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint1]
  rw [h1, h2]
end GlobalTheory
