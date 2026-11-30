-- Prove2me | solution 1 for bessel_energy_deriv_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:08.57095+00:00
-- url     : https://prove2.me/submissions/05fd6b7c-edf7-438e-b69c-c29ebad7eb2f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k r : ℝ} (hk : 0 < k) (hr : 0 < r) {n : ℤ} (F g : ℂ) :
    -(|(n : ℝ) ^ 2 - 1 / 4| / k / r ^ 2) * (r * (‖g‖ ^ 2 + k ^ 2 * ‖F‖ ^ 2)) ≤
      (((n : ℝ) ^ 2 - 1 / 4) / r * (star F * g + star g * F)).re := by
  set m : ℝ := (n : ℝ) ^ 2 - 1 / 4
  have hcoe : (((n : ℝ) ^ 2 - 1 / 4) / r * (star F * g + star g * F) : ℂ) =
      ((m / r : ℝ) : ℂ) * (star F * g + star g * F) := by simp [m]
  rw [hcoe]
  have hn : ‖((m / r : ℝ) : ℂ) * (star F * g + star g * F)‖ ≤ |m| / r * (2 * ‖F‖ * ‖g‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hr]
    gcongr
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, norm_star]; ring
  have hre := Complex.abs_re_le_norm (((m / r : ℝ) : ℂ) * (star F * g + star g * F))
  have hsq : 0 ≤ |m| / (k * r) * (‖g‖ - k * ‖F‖) ^ 2 := by positivity
  have e : |m| / (k * r) * (‖g‖ - k * ‖F‖) ^ 2 =
      |m| / k / r ^ 2 * (r * (‖g‖ ^ 2 + k ^ 2 * ‖F‖ ^ 2)) - |m| / r * (2 * ‖F‖ * ‖g‖) := by
    field_simp; ring
  linarith [neg_abs_le (((m / r : ℝ) : ℂ) * (star F * g + star g * F)).re]
