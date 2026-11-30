-- Prove2me | solution 1 for FiniteEnergyPlane.exists_gauge_of_hasLoopWind
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-28T10:48:19.674054+00:00
-- url     : https://prove2.me/submissions/0eadd5b1-539d-4457-9a21-c2ecf2c27f2e

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_fe.hex_2a.Thm_FiniteEnergyPlane_exists_contDiff_periodic_log
import Theorems.hex_81.hex_98.Thm_FiniteEnergyPlane_contDiffOn_comp_arg
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct



/-! Child G of `disk_riemannHilbert_exists_interpolating`: the gauge. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_gauge_of_hasLoopWind_aux (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ (∀ ζ, g ζ ≠ 0) ∧
      ∀ t : ℝ, ∃ s : ℝ, s ≠ 0 ∧ φ t = s • (g (ccwLoop 1 t) * ccwLoop 1 t ^ k) := by
  obtain ⟨-, hper, hne, θ, hθc, hθ, hθ1⟩ := hk
  have hc : ContDiff ℝ ∞ (ccwLoop 1) := by
    unfold ccwLoop
    have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    exact contDiff_const.mul (ContDiff.cexp (h1.mul (contDiff_const (c := Complex.I))))
  have hc1 : ∀ t, ccwLoop 1 t = Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := fun t => by
    simp only [ccwLoop, Complex.ofReal_one, one_mul]
  have hcn : ∀ t, ‖ccwLoop 1 t‖ = 1 := fun t => by
    rw [hc1, Complex.norm_exp_ofReal_mul_I]
  have hcper : Function.Periodic (ccwLoop 1) 1 := by
    intro t
    rw [hc1, hc1, show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcne : ∀ t, ccwLoop 1 t ^ k ≠ 0 := fun t =>
    pow_ne_zero _ (by rw [← norm_ne_zero_iff, hcn]; exact one_ne_zero)
  have hck : ∀ t, ccwLoop 1 t ^ k = Complex.exp (((2 * π * k * t : ℝ) : ℂ) * Complex.I) := by
    intro t
    rw [hc1, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  set ψ : ℝ → ℂ := fun t => φ t * (ccwLoop 1 t ^ k)⁻¹ with hψdef
  have hψ : ContDiff ℝ ∞ ψ := hφ.mul ((hc.pow k).inv hcne)
  have hψper : Function.Periodic ψ 1 := fun t => by simp only [hψdef, hper t, hcper t]
  have hψne : ∀ t, ψ t ≠ 0 := fun t => mul_ne_zero (hne t) (inv_ne_zero (hcne t))
  have hpol : ∀ t, ψ t = (‖ψ t‖ : ℂ) *
      Complex.exp (((θ t - 2 * π * k * t : ℝ) : ℂ) * Complex.I) := by
    intro t
    have hn : ‖ψ t‖ = ‖φ t‖ := by
      simp only [hψdef, norm_mul, norm_inv, norm_pow, hcn, one_pow, inv_one, mul_one]
    rw [hn]
    simp only [hψdef]
    rw [hck, ← Complex.exp_neg]
    conv_lhs => rw [hθ t]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have h01 : θ 1 - 2 * π * k * 1 = θ 0 - 2 * π * k * 0 := by
    push_cast at hθ1; linarith
  obtain ⟨L, hL, hLper, hLexp⟩ := exists_contDiff_periodic_log ψ hψ hψper hψne
    (fun t => θ t - 2 * π * k * t) (by fun_prop) hpol h01
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set H : ℂ → ℂ := fun ζ => ((1 - b ζ : ℝ) : ℂ) * L (Complex.arg ζ / (2 * π)) with hHdef
  have hH : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ
      have : H =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
        have : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
        simp [hHdef, this]
      exact contDiffAt_const.congr_of_eventuallyEq this
    · have hon : ContDiffOn ℝ ∞ H {0}ᶜ :=
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub b.contDiff)).contDiffOn).mul
          (contDiffOn_comp_arg hL hLper)
      exact hon.contDiffAt (isOpen_compl_singleton.mem_nhds hζ)
  refine ⟨fun ζ => Complex.exp (H ζ), hH.cexp, fun ζ => Complex.exp_ne_zero _,
    fun t => ⟨1, one_ne_zero, ?_⟩⟩
  have hb0 : b (ccwLoop 1 t) = 0 := b.zero_of_le_dist (by
    rw [dist_zero_right, hcn]; norm_num)
  have harg : L (Complex.arg (ccwLoop 1 t) / (2 * π)) = L t := by
    rw [hc1, Complex.arg_exp_mul_I, ← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
    have : (2 * π * t - (toIocDiv Real.two_pi_pos (-π) (2 * π * t) : ℝ) * (2 * π)) / (2 * π) =
        t - (toIocDiv Real.two_pi_pos (-π) (2 * π * t) : ℤ) * 1 := by
      field_simp
    rw [this, hLper.sub_int_mul_eq]
  simp only [hHdef, hb0, sub_zero, Complex.ofReal_one, one_mul, harg, hLexp, one_smul, hψdef]
  rw [inv_mul_cancel_right₀ (hcne t)]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ (∀ ζ, g ζ ≠ 0) ∧
      ∀ t : ℝ, ∃ s : ℝ, s ≠ 0 ∧ φ t = s • (g (ccwLoop 1 t) * ccwLoop 1 t ^ k) :=
  exists_gauge_of_hasLoopWind_aux φ hφ k hk
