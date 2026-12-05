-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.kernelContinuousOfRenewalDensityEquationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:02:45.836088+00:00
-- url     : https://prove2.me/submissions/fba0f822-41f0-4813-9819-2e70212fda8c

import Theorems.hex_86.hex_e0.Thm_Kyprianou_Ch08_StageB_integrableConvolutionContinuousAboveZeroOfLocalBoundsV1
import Theorems.hex_31.hex_8e.Thm_Kyprianou_Ch08_StageB_antitoneEqOnPositiveOfAeEqContinuousV1
import Theorems.hex_1e.hex_90.Thm_AvramDividend_Classical_real_nonnegative_density_measure_convolution_eq_withDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

theorem solution (κ f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hκmeas : Measurable κ) (hfmeas : Measurable f)
    (hκi : Integrable κ volume) (hfi : Integrable f volume)
    (hκzero : ∀ x, x ≤ 0 → κ x = 0) (hfzero : ∀ x, x ≤ 0 → f x = 0)
    (hκp : ∀ x, 0 ≤ κ x) (hfp : ∀ x, 0 ≤ f x)
    (hκanti : AntitoneOn κ (Ioi (0 : ℝ)))
    (hfcont : ContinuousOn f (Ioi (0 : ℝ)))
    (hM : volume.withDensity (fun x => ENNReal.ofReal (f x)) =
      ENNReal.ofReal c • volume.withDensity (fun x => ENNReal.ofReal (κ x)) +
      (volume.withDensity (fun x => ENNReal.ofReal (κ x))).conv
        (volume.withDensity (fun x => ENNReal.ofReal (f x)))) :
    ContinuousOn κ (Ioi (0 : ℝ)) := by
  let J : ℝ → ℝ := fun x => ∫ y, κ y * f (x-y)
  have hκB (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, δ ≤ y → ‖κ y‖ ≤ C := by
    refine ⟨κ δ, hκp δ, ?_⟩
    intro y hy
    rw [Real.norm_of_nonneg (hκp y)]
    exact hκanti (show δ ∈ Ioi (0 : ℝ) from hδ)
      (show y ∈ Ioi (0 : ℝ) from hδ.trans_le hy) hy
  have hlocal (R : ℝ) (hR : 0 < R) :
      ContinuousOn J (Ioo (0 : ℝ) R) ∧
        (∀ x ∈ Ioo (0 : ℝ) R, Integrable (fun y => κ y * f (x-y)) volume) := by
    let fR : ℝ → ℝ := (Iic R).indicator f
    have hfRi : Integrable fR volume := hfi.indicator measurableSet_Iic
    have hfRB (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, δ ≤ y → ‖fR y‖ ≤ C := by
      have h_c : ContinuousOn (fun x => ‖f x‖) (Icc δ R) :=
        (hfcont.norm).mono (fun x hx => hδ.trans_le hx.1)
      obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image h_c
      refine ⟨max 0 C, le_max_left _ _, ?_⟩
      intro y hy
      by_cases hyR : y ∈ Iic R
      · rw [show fR y = f y from indicator_of_mem hyR _]
        exact (hC (mem_image_of_mem _ (show y ∈ Icc δ R from ⟨hy,hyR⟩))).trans (le_max_right _ _)
      · rw [show fR y = 0 from indicator_of_notMem hyR _, norm_zero]
        exact le_max_left _ _
    have H := integrableConvolutionContinuousAboveZeroOfLocalBoundsV1 κ fR hκi hfRi hκB hfRB
    have heq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) R) (y : ℝ) :
        κ y * f (x-y) = κ y * fR (x-y) := by
      by_cases hy : 0 < y
      · have hxR : x-y ∈ Iic R := by
          change x-y ≤ R
          linarith [hx.2]
        rw [show fR (x-y) = f (x-y) from indicator_of_mem hxR _]
      · rw [hκzero y (le_of_not_gt hy), zero_mul, zero_mul]
    refine ⟨(H.1.mono Ioo_subset_Ioi_self).congr ?_, ?_⟩
    · intro x hx
      exact integral_congr_ae (ae_of_all _ (heq x hx))
    · intro x hx
      simp_rw [heq x hx]
      exact H.2 x hx.1
  have hJc : ContinuousOn J (Ioi (0 : ℝ)) := by
    intro x hx
    have hxp : 0 < x := hx
    have hR : 0 < x+1 := by linarith
    have hxx : x ∈ Ioo (0 : ℝ) (x+1) := ⟨hxp, by linarith⟩
    exact (((hlocal (x+1) hR).1 x hxx).continuousAt (isOpen_Ioo.mem_nhds hxx)).continuousWithinAt
  have hJp (x : ℝ) : 0 ≤ J x := integral_nonneg (fun y => mul_nonneg (hκp y) (hfp (x-y)))
  have hJi (x : ℝ) : Integrable (fun y => κ y * f (x-y)) volume := by
    by_cases hx : 0 < x
    · exact (hlocal (x+1) (by linarith)).2 x ⟨hx, by linarith⟩
    · have hz (y : ℝ) : κ y * f (x-y) = 0 := by
        by_cases hy : 0 < y
        · rw [hfzero _ (by linarith : x-y ≤ 0), mul_zero]
        · rw [hκzero _ (le_of_not_gt hy), zero_mul]
      simp_rw [hz]
      exact integrable_zero _ _ _
  have hJm : Measurable J := by
    have hm : Measurable (fun p : ℝ × ℝ => κ p.2 * f (p.1 - p.2)) :=
      (hκmeas.comp measurable_snd).mul (hfmeas.comp (measurable_fst.sub measurable_snd))
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  let p : ℝ → ℝ := fun x => c * κ x + J x
  have hp0 (x : ℝ) : 0 ≤ p x := add_nonneg (mul_nonneg hc.le (hκp x)) (hJp x)
  have hpm : Measurable p := (measurable_const.mul hκmeas).add hJm
  have hEqM : volume.withDensity (fun x => ENNReal.ofReal (f x)) =
      volume.withDensity (fun x => ENNReal.ofReal (p x)) := by
    rw [hM, AvramDividend.Classical.real_nonnegative_density_measure_convolution_eq_withDensity
      κ f hκp hfp hκmeas hfmeas hJi]
    rw [← withDensity_smul (ENNReal.ofReal c) hκmeas.ennreal_ofReal]
    let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal c * ENNReal.ofReal (κ x)
    have hgm : Measurable g := measurable_const.mul hκmeas.ennreal_ofReal
    change volume.withDensity g + volume.withDensity (fun x => ENNReal.ofReal (J x)) = _
    rw [← withDensity_add_left hgm]
    congr 1
    funext x
    change ENNReal.ofReal c * ENNReal.ofReal (κ x) + ENNReal.ofReal (J x) = ENNReal.ofReal (p x)
    rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_add (mul_nonneg hc.le (hκp x)) (hJp x)]
  have hEqE := (withDensity_eq_iff_of_sigmaFinite (μ := (volume : Measure ℝ))
    hfmeas.ennreal_ofReal.aemeasurable hpm.ennreal_ofReal.aemeasurable).mp hEqM
  have hEq : κ =ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))]
      (fun x => (f x - J x) / c) := by
    apply ae_restrict_of_ae
    filter_upwards [hEqE] with x hx
    have h := congrArg ENNReal.toReal hx
    rw [ENNReal.toReal_ofReal (hfp x), ENNReal.toReal_ofReal (hp0 x)] at h
    change f x = c * κ x + J x at h
    apply (eq_div_iff hc.ne').2
    linarith
  have hH : ContinuousOn (fun x => (f x - J x) / c) (Ioi (0 : ℝ)) :=
    (hfcont.sub hJc).div continuousOn_const (fun _ _ => hc.ne')
  exact hH.congr (antitoneEqOnPositiveOfAeEqContinuousV1 κ _ hκanti hH hEq)


