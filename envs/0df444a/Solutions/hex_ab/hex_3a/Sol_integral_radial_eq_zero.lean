-- Prove2me | solution 1 for integral_radial_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:17.56177+00:00
-- url     : https://prove2.me/submissions/ff775bc7-c5cd-45bd-b64a-5f2ba956f0da

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a0.hex_98.Thm_polar_mem_ball
public import Theorems.hex_d7.hex_8d.Thm_two_pi_ne_zero_complex
public import Theorems.hex_25.hex_76.Thm_polarCoord_symm_eq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {χ0 : ℝ → ℝ} (hχ : Continuous χ0) {ρ1 R : ℝ} (hρR : ρ1 < R)
    (hχ0 : ∀ r, ρ1 ≤ r → χ0 r = 0) {g : ℂ → ℂ} (hg : ContinuousOn g (ball 0 R))
    (hmean : ∀ ρ ∈ Ioo 0 R, angCoeff g 0 ρ = 0) :
    ∫ y, (χ0 ‖y‖ : ℂ) * g y = 0 := by
  rw [← Complex.integral_comp_polarCoord_symm]
  set F : ℝ × ℝ → ℂ := fun p => ((p.1 * χ0 p.1 : ℝ) : ℂ) * g (p.1 * cexp (p.2 * I)) with hF
  have hcongr : ∀ p ∈ polarCoord.target,
      p.1 • ((χ0 ‖Complex.polarCoord.symm p‖ : ℂ) * g (Complex.polarCoord.symm p)) = F p := by
    rintro p hp
    rw [polarCoord_target] at hp
    have hp1 : 0 < p.1 := hp.1
    rw [polarCoord_symm_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp1, hF, real_smul]
    push_cast; ring
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target]
  have hFint : IntegrableOn F (Ioi 0 ×ˢ Ioo (-π) π) := by
    have hcont : ContinuousOn F (Icc 0 ρ1 ×ˢ Icc (-π) π) := by
      refine ContinuousOn.mul (by fun_prop) ?_
      refine hg.comp (by fun_prop) fun p hp => ?_
      have : |p.1| < R := by rw [abs_of_nonneg hp.1.1]; exact hp.1.2.trans_lt hρR
      exact polar_mem_ball p.2 this
    refine (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).of_forall_diff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro p ⟨⟨hp1, hp2⟩, hpn⟩
    have : ρ1 < p.1 := by
      by_contra h
      exact hpn ⟨⟨le_of_lt hp1, not_lt.1 h⟩, hp2.1.le, hp2.2.le⟩
    simp [hF, hχ0 p.1 this.le]
  have hprod := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) F
    (s := Ioi 0) (t := Ioo (-π) π) (by rw [← Measure.volume_eq_prod]; exact hFint)
  rw [← Measure.volume_eq_prod] at hprod
  rw [hprod]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
  simp only [hF]
  rw [integral_const_mul]
  by_cases hr1 : ρ1 ≤ r
  · simp [hχ0 r hr1]
  have hrR : r ∈ Ioo 0 R := ⟨hr, (not_le.1 hr1).trans hρR⟩
  have hper : Function.Periodic (fun θ : ℝ => g (r * cexp (θ * I))) (2 * π) := fun θ => by
    simp only
    congr 2
    rw [show ((θ + 2 * π : ℝ) : ℂ) * I = θ * I + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hint : ∫ θ in Ioo (-π) π, g (r * cexp (θ * I)) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
      show ∫ θ in (-π)..π, g (r * cexp (θ * I)) = ∫ θ in (-π)..(-π + 2 * π), g (r * cexp (θ * I))
        by rw [show -π + 2 * π = π by ring], hper.intervalIntegral_add_eq (-π) 0, zero_add]
    have h := hmean r hrR
    unfold angCoeff at h
    simp only [Int.cast_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero two_pi_ne_zero_complex)
  rw [hint, mul_zero]
