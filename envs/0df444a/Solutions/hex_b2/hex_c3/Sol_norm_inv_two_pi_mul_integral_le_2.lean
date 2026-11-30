-- Prove2me | solution 2 for norm_inv_two_pi_mul_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:38:48.15032+00:00
-- url     : https://prove2.me/submissions/1900aa11-9a28-47c4-a14a-837d1e6ec32b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_01.hex_49.Thm_norm_inv_two_pi

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {f : ℝ → ℂ} {M : ℝ} (h : ∀ θ, ‖f θ‖ ≤ M) :
    ‖(2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ‖ ≤ M := by
  rw [norm_mul, norm_inv_two_pi]
  have h1 : ‖∫ θ in (0 : ℝ)..2 * π, f θ‖ ≤ M * |2 * π - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => h θ
  rw [sub_zero, abs_of_pos (by positivity)] at h1
  calc (2 * π)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * π, f θ‖ ≤ (2 * π)⁻¹ * (M * (2 * π)) := by gcongr
    _ = M := by field_simp
