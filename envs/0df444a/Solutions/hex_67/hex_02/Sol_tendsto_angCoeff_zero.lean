-- Prove2me | solution 1 for tendsto_angCoeff_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:09.022772+00:00
-- url     : https://prove2.me/submissions/76542d15-8836-468f-9467-1673a196cb9f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b2.hex_c3.Thm_norm_inv_two_pi_mul_integral_le
public import Theorems.hex_55.hex_44.Thm_continuous_polar_ball
public import Theorems.hex_d7.hex_8d.Thm_two_pi_ne_zero_complex

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {v : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hv : ContinuousOn v (ball 0 R)) :
    Tendsto (angCoeff v 0) (𝓝[>] 0) (𝓝 (v 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hv0 : ContinuousAt v 0 := hv.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  obtain ⟨η, hη, hηv⟩ := Metric.continuousAt_iff.1 hv0 (ε / 2) (by linarith)
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 (min η R) := Ioo_mem_nhdsGT (lt_min hη hR)
  filter_upwards [hev] with ρ hρ
  have hρR : |ρ| < R := by rw [abs_of_pos hρ.1]; exact hρ.2.trans_le (min_le_right _ _)
  have hc := continuous_polar_ball hv hρR
  have e : angCoeff v 0 ρ - v 0 =
      (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (v (ρ * cexp (θ * I)) - v 0) := by
    unfold angCoeff
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [Int.cast_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, sub_zero,
      real_smul]
    rw [mul_sub]
    congr 1
    field_simp [two_pi_ne_zero_complex]
    push_cast; ring
  rw [dist_eq_norm, e]
  refine (norm_inv_two_pi_mul_integral_le fun θ => ?_).trans_lt (by linarith : ε / 2 < ε)
  rw [← dist_eq_norm]
  refine (hηv ?_).le
  rw [dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hρ.1]
  exact hρ.2.trans_le (min_le_left _ _)
