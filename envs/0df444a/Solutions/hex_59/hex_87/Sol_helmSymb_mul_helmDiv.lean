-- Prove2me | solution 1 for helmSymb_mul_helmDiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:03.032463+00:00
-- url     : https://prove2.me/submissions/97dac5c4-d574-49b7-a4c8-800f335b0a1d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : 0 < k) {F : ℂ → ℂ}
    (hvan : ∀ ξ : ℂ, ‖ξ‖ = k / (2 * π) → F ξ = 0) (ξ : ℂ) :
    (helmSymb k ξ : ℂ) * helmDiv k F ξ = F ξ := by
  unfold helmDiv
  by_cases h : helmSymb k ξ = 0
  · have hξ : ‖ξ‖ = k / (2 * π) := by
      unfold helmSymb at h
      have hp := Real.pi_pos
      have h2 : (2 * π * ‖ξ‖ - k) * (2 * π * ‖ξ‖ + k) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h2 with h3 | h3
      · field_simp; linarith
      · nlinarith [norm_nonneg ξ]
    rw [hvan ξ hξ]; simp
  · rw [mul_div_cancel₀]; exact_mod_cast h
