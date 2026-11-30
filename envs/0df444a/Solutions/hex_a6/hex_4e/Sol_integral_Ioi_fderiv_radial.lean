-- Prove2me | solution 1 for integral_Ioi_fderiv_radial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:00:45.53564+00:00
-- url     : https://prove2.me/submissions/5e5a0c2f-afff-4238-92fa-97838e064c3f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_a6.hex_f8.Thm_exists_radius_fderiv_eq_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h)
    (w e : ℂ) (he : ‖e‖ = 1) :
    ∫ r in Ioi (0 : ℝ), fderiv ℝ h (w - r * e) e = h w := by
  obtain ⟨R, hR, hRz⟩ := exists_radius_fderiv_eq_zero hc w
  have hd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  set g : ℝ → ℝ := fun r => -h (w - r * e)
  have hg' : ∀ r : ℝ, HasDerivAt g (fderiv ℝ h (w - r * e) e) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => w - (r : ℂ) * e) (-e) r := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const e).const_sub w
      simpa using this
    have h2 := (hd (w - r * e)).hasFDerivAt.comp_hasDerivAt r h1
    have h3 := h2.neg
    convert! h3 using 1
    simp only [map_neg, neg_neg]
  have hcont : Continuous fun r : ℝ => fderiv ℝ h (w - r * e) e :=
    (hcd.comp (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const))).clm_apply
      continuous_const
  have hzero : ∀ r : ℝ, R < r → fderiv ℝ h (w - r * e) e = 0 ∧ g r = 0 := by
    intro r hr
    have hn : R < ‖(r : ℂ) * e‖ := by
      rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hr.trans_le (le_abs_self r)
    obtain ⟨h1, h2⟩ := hRz _ hn
    exact ⟨by rw [h1]; simp, by simp [g, h2]⟩
  have hint : IntegrableOn (fun r : ℝ => fderiv ℝ h (w - r * e) e) (Ioi 0) := by
    refine IntegrableOn.of_forall_diff_eq_zero
      (hcont.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := R)))
      measurableSet_Ioi fun r hr => ?_
    have : R < r := by
      simp only [mem_diff, mem_Ioi, mem_Icc, not_and, not_le] at hr
      exact hr.2 hr.1.le
    exact (hzero r this).1
  have hlim : Tendsto g atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with r hr
    exact (hzero r hr).2.symm
  have := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0) (f := g)
    (f' := fun r => fderiv ℝ h (w - r * e) e)
    (by
      have : Continuous g := by
        exact (hd.continuous.comp (continuous_const.sub
          (Complex.continuous_ofReal.mul continuous_const))).neg
      exact this.continuousWithinAt)
    (fun r _ => hg' r) hint hlim
  rw [this]
  simp [g]
