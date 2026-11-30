-- Prove2me | solution 1 for norm_le_dist_circle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:36.798519+00:00
-- url     : https://prove2.me/submissions/44eb463d-d2c3-46b8-89da-cf5848b953e3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {F : ℂ → ℂ} {L r0 : ℝ} (hr0 : 0 < r0)
    (hL : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) (hvan : ∀ ξ : ℂ, ‖ξ‖ = r0 → F ξ = 0) (ξ : ℂ) :
    ‖F ξ‖ ≤ L * |‖ξ‖ - r0| := by
  by_cases hξ : ξ = 0
  · subst hξ
    have := hL 0 (r0 : ℂ)
    rw [hvan (r0 : ℂ) (by simp [abs_of_pos hr0]), sub_zero, zero_sub, norm_neg] at this
    simpa [abs_of_pos hr0] using this
  · have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    set η : ℂ := ((r0 / ‖ξ‖ : ℝ) : ℂ) * ξ
    have hη : ‖η‖ = r0 := by
      simp only [η, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hr0,
        abs_norm]
      field_simp
    have := hL ξ η
    rw [hvan η hη, sub_zero] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    have : ξ - η = ((1 - r0 / ‖ξ‖ : ℝ) : ℂ) * ξ := by simp only [η]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← abs_norm ξ, ← abs_mul, abs_norm]
    congr 1; field_simp
