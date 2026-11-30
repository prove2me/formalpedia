-- Prove2me | solution 1 for integral_fderiv_div_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:03:07.209997+00:00
-- url     : https://prove2.me/submissions/5018894f-48ce-4094-8a1a-42715145efda

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_a6.hex_f8.Thm_exists_radius_fderiv_eq_zero
public import Theorems.hex_a6.hex_4e.Thm_integral_Ioi_fderiv_radial

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h)
    (w : ℂ) :
    ∫ η, fderiv ℝ h η (w - η) * (‖w - η‖ ^ 2)⁻¹ = 2 * π * h w := by
  set φ : ℂ → ℝ := fun y => fderiv ℝ h (w - y) y * (‖y‖ ^ 2)⁻¹
  have h1 : (∫ η, fderiv ℝ h η (w - η) * (‖w - η‖ ^ 2)⁻¹) = ∫ y, φ y := by
    have := integral_sub_left_eq_self φ (μ := (volume : Measure ℂ)) w
    rw [← this]
    simp [φ]
  rw [h1, ← Complex.integral_comp_polarCoord_symm φ]
  set e : ℝ → ℂ := fun θ => Real.cos θ + Real.sin θ * Complex.I
  have he : ∀ θ, ‖e θ‖ = 1 := fun θ => by
    have : e θ = Complex.exp (θ * Complex.I) := by
      rw [Complex.exp_mul_I]; simp [e, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [this, Complex.norm_exp_ofReal_mul_I]
  set ψ : ℝ × ℝ → ℝ := fun p => fderiv ℝ h (w - p.1 * e p.2) (e p.2)
  have h2 : (∫ p in polarCoord.target, p.1 • φ (Complex.polarCoord.symm p)) =
      ∫ p in polarCoord.target, ψ p := by
    refine setIntegral_congr_fun (polarCoord.open_target.measurableSet) fun p hp => ?_
    have hr : 0 < p.1 := hp.1
    simp only [Complex.polarCoord_symm_apply, φ, ψ, smul_eq_mul]
    have hn : ‖(p.1 : ℂ) * e p.2‖ = p.1 := by
      rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    change p.1 * (fderiv ℝ h (w - p.1 * e p.2) (p.1 * e p.2) * (‖(p.1 : ℂ) * e p.2‖ ^ 2)⁻¹) = _
    rw [hn]
    have : (p.1 : ℂ) * e p.2 = p.1 • e p.2 := by simp
    rw [this, map_smul, smul_eq_mul]
    field_simp
  rw [h2]
  -- Fubini
  obtain ⟨R, hR, hRz⟩ := exists_radius_fderiv_eq_zero hc w
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hecont : Continuous e := by fun_prop
  have hψc : Continuous ψ :=
    (hcd.comp (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).mul
      (hecont.comp continuous_snd)))).clm_apply (hecont.comp continuous_snd)
  have hψint : IntegrableOn ψ (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    refine IntegrableOn.of_forall_diff_eq_zero
      (hψc.continuousOn.integrableOn_compact ((isCompact_Icc (a := (0 : ℝ)) (b := R)).prod
        (isCompact_Icc (a := -π) (b := π))))
      (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have hRp : R < p.1 := by
      by_contra hc'
      exact h3 ⟨⟨(mem_Ioi.1 h1).le, not_lt.1 hc'⟩, (mem_Ioo.1 h2).1.le, (mem_Ioo.1 h2).2.le⟩
    have hn : R < ‖(p.1 : ℂ) * e p.2‖ := by
      rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hRp.trans_le (le_abs_self _)
    simp only [ψ, (hRz _ hn).1, ContinuousLinearMap.zero_apply]
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict] at *
  rw [IntegrableOn, ← Measure.prod_restrict] at hψint
  rw [integral_prod_symm ψ hψint]
  have h3 : ∀ θ, (∫ r in Ioi (0 : ℝ), ψ (r, θ)) = h w := fun θ =>
    integral_Ioi_fderiv_radial hh hc w (e θ) (he θ)
  simp_rw [h3]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
  ring
