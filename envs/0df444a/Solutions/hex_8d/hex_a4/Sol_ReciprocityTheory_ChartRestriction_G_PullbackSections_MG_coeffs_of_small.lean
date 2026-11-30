-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.coeffs_of_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:02:25.757651+00:00
-- url     : https://prove2.me/submissions/17fa158f-c7da-4358-9659-48ddd93ce377

import Mathlib
import Definitions.hex_bd.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelGamA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
open Matrix
variable {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
theorem _root_.solution (a b c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ s : ℂ, ‖s‖ < δ → a + s * b - s ^ 2 * c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha : a = 0 := by simpa using h 0 (by simpa using hδ)
  have htn : ‖((δ / 2 : ℝ) : ℂ)‖ = δ / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have ht : ‖((δ / 2 : ℝ) : ℂ)‖ < δ := by rw [htn]; linarith
  have ht2 : ‖((δ / 2 : ℝ) : ℂ) / 2‖ < δ := by
    rw [norm_div, htn, Complex.norm_two]
    linarith
  have htne : ((δ / 2 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at htn
    linarith
  have h1 := h _ ht
  have h2 := h _ ht2
  rw [ha, zero_add] at h1 h2
  have e1 : b - ((δ / 2 : ℝ) : ℂ) * c = 0 := by
    have h3 : ((δ / 2 : ℝ) : ℂ) * (b - ((δ / 2 : ℝ) : ℂ) * c) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 htne
    · exact h4
  have e2 : b - ((δ / 2 : ℝ) : ℂ) / 2 * c = 0 := by
    have h3 : ((δ / 2 : ℝ) : ℂ) / 2 * (b - ((δ / 2 : ℝ) : ℂ) / 2 * c) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 (div_ne_zero htne two_ne_zero)
    · exact h4
  have hc : c = 0 := by
    have h3 : ((δ / 2 : ℝ) : ℂ) / 2 * c = 0 := by linear_combination e2 - e1
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 (div_ne_zero htne two_ne_zero)
    · exact h4
  refine ⟨ha, ?_, hc⟩
  linear_combination e1 + ((δ / 2 : ℝ) : ℂ) * hc
end ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
