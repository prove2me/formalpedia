-- Prove2me | solution 1 for lintegral_ball_polar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:19.44297+00:00
-- url     : https://prove2.me/submissions/b475537e-55fe-460f-b8f8-acfbd25f5cf2

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution {b : ℝ} (g : ℂ → ENNReal) (hg : Measurable g) :
    ∫⁻ z in ball 0 b, g z =
      ∫⁻ r in Ioo 0 b, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * g (r * exp (θ * I)) := by
  have hsymm : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = p.1 * exp (p.2 * I) := fun p => by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hmeas : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • (ball (0 : ℂ) b).indicator g (Complex.polarCoord.symm p) := by
    have hc : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I) := by fun_prop
    have h2 : Measurable fun p : ℝ × ℝ => (ball (0 : ℂ) b).indicator g (Complex.polarCoord.symm p) := by
      simp only [hsymm]
      exact (hg.indicator measurableSet_ball).comp hc.measurable
    exact (ENNReal.measurable_ofReal.comp measurable_fst).smul h2
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hmeas.aemeasurable]
  rw [show Ioo (0 : ℝ) b = Iio b ∩ Ioi 0 from Iio_inter_Ioi.symm,
    ← setLIntegral_indicator measurableSet_Iio]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  by_cases hrb : r < b
  · rw [indicator_of_mem (show r ∈ Iio b from hrb)]
    refine lintegral_congr fun θ => ?_
    have hmem : (r : ℂ) * exp (θ * I) ∈ ball (0 : ℂ) b := by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < r from hr)]
      exact hrb
    simp only [hsymm, smul_eq_mul, indicator_of_mem hmem]
  · rw [indicator_of_notMem (show r ∉ Iio b from hrb)]
    refine (lintegral_congr fun θ => ?_).trans lintegral_zero
    have hmem : (r : ℂ) * exp (θ * I) ∉ ball (0 : ℂ) b := by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < r from hr)]
      exact hrb
    simp only [hsymm, smul_eq_mul, indicator_of_notMem hmem, mul_zero]
