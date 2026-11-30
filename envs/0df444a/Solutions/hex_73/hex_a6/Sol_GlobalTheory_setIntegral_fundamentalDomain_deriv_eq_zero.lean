-- Prove2me | solution 1 for GlobalTheory.setIntegral_fundamentalDomain_deriv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:40:52.181903+00:00
-- url     : https://prove2.me/submissions/62ef560e-3072-4ddd-851c-67f425aeb962

import Mathlib
import Definitions.hex_ae.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainLineDerivativeIntegral
import Theorems.hex_d5.hex_2e.Thm_GlobalTheory_setIntegral_mul_right_eq_of_fundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
namespace GlobalTheory
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (Γ : Subgroup G) [Countable Γ] (D : Set G),
    IsFundamentalDomain Γ D μ → ∀ (f f' : G → ℂ) (γ : ℝ → G) (b : G → ℝ), (∀ s t, γ (s + t) = γ s * γ t) →
    (∀ δ ∈ Γ, ∀ g, f (δ * g) = f g) → Continuous f → Continuous f' → IntegrableOn f D μ → IntegrableOn b D μ →
    (∀ g, HasDerivAt (fun s => f (g * γ s)) (f' g) 0) → (∀ g ∈ D, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖f' (g * γ t)‖ ≤ b g) →
    ∫ g in D, f' g ∂μ = 0 := by
  intro G _ _ _ _ _ μ _ _ Γ _ D hD f f' γ b hγ hf hfc hf'c hfi hbi hder hb
  have hγ0 : γ 0 = 1 := by
    have h := hγ 0 0
    rw [add_zero] at h
    exact (mul_eq_left.mp h.symm)

  have hderT : ∀ g t, HasDerivAt (fun s => f (g * γ s)) (f' (g * γ t)) t := by
    intro g t
    have h0 : HasDerivAt (fun s => f (g * γ t * γ s)) (f' (g * γ t)) (t - t) := by
      rw [sub_self]; exact hder _
    have h1 := h0.comp_sub_const t t
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [Function.comp, mul_assoc, ← hγ]
    congr 2; ring_nf
  have hball : Metric.ball (0:ℝ) 1 = Set.Ioo (-1) 1 := by
    rw [Real.ball_eq_Ioo]; norm_num
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict D)
    (F := fun (t : ℝ) g => f (g * γ t)) (F' := fun (t : ℝ) g => f' (g * γ t)) (x₀ := 0)
    (bound := b) (Metric.ball_mem_nhds (0:ℝ) one_pos)
    (Filter.Eventually.of_forall fun t =>
      ((hfc.comp (continuous_id.mul continuous_const)).measurable).aestronglyMeasurable)
    (by simp only [hγ0, mul_one]; exact hfi)
    (((hf'c.comp (continuous_id.mul continuous_const)).measurable).aestronglyMeasurable)
    ((ae_restrict_iff'₀ hD.nullMeasurableSet).mpr
      (Filter.Eventually.of_forall fun g hg t ht => hb g hg t (hball ▸ ht)))
    hbi
    (Filter.Eventually.of_forall fun g t _ => hderT g t)
  have hconst : (fun t : ℝ => ∫ g in D, f (g * γ t) ∂μ) = fun _ => ∫ g in D, f g ∂μ := by
    funext t
    exact GlobalTheory.setIntegral_mul_right_eq_of_fundamentalDomain μ Γ D hD f hf (γ t)
  have h2 := key.2
  rw [hconst] at h2
  have h3 := h2.unique (hasDerivAt_const (0:ℝ) (∫ g in D, f g ∂μ))
  simpa [hγ0] using h3
end GlobalTheory
