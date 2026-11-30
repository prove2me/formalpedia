-- Prove2me | solution 1 for norm_inv_two_pi_mul_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:06:01.164131+00:00
-- url     : https://prove2.me/submissions/c8df9b62-ec2f-4fd7-8a7d-fd6079d368c3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem solution {f : ℝ → ℂ} {M : ℝ} (h : ∀ θ, ‖f θ‖ ≤ M) :
    ‖(2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ‖ ≤ M := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := M) (f := f) (fun x _ => h x)
  rw [sub_zero, abs_of_pos hp] at h1
  have hn : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hp.le]
  rw [norm_mul, norm_inv, hn, inv_mul_le_iff₀ hp]
  linarith
