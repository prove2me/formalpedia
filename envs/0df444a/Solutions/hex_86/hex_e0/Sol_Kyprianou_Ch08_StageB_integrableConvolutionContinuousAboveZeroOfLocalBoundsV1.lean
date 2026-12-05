-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.integrableConvolutionContinuousAboveZeroOfLocalBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:53:39.058187+00:00
-- url     : https://prove2.me/submissions/40825270-f6f4-46af-b295-3dd6e71a7acf

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped ENNReal Topology Convolution
set_option autoImplicit false

private theorem mulInt {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (C : ℝ) (_hC : 0 ≤ C) (hgB : ∀ y, ‖g y‖ ≤ C) (x : ℝ) :
    Integrable (fun y => f y * g (x-y)) volume := by
  have hg' := ((volume : Measure ℝ).measurePreserving_sub_left x).integrable_comp_of_integrable hg
  exact (hf.norm.const_mul C).mono'
    (hf.aestronglyMeasurable.mul hg'.aestronglyMeasurable) <|
      ae_of_all _ fun y => by
        rw [norm_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hgB _) (norm_nonneg _)

private theorem boundedConvolutionContinuous (f g : ℝ → ℝ) (hf : Integrable f volume)
    (hg : Integrable g volume) (C : ℝ) (hC : 0 ≤ C)
    (hgB : ∀ y, ‖g y‖ ≤ C) :
    Continuous (fun x : ℝ => ∫ y : ℝ, f y * g (x-y)) := by
  apply continuous_iff_continuousAt.2
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := ε / (4*(C+1))
  have hδ : 0 < δ := by
    have : 0 < C+1 := by linarith
    dsimp [δ]
    positivity
  have hfLp : MemLp f 1 volume := memLp_one_iff_integrable.2 hf
  obtain ⟨u, hucomp, hApprox, huC, huLp⟩ :=
    hfLp.exists_hasCompactSupport_eLpNorm_sub_le (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (ENNReal.ofReal_pos.mpr hδ).ne'
  have huI : Integrable u volume := memLp_one_iff_integrable.1 huLp
  have hApproxR : (∫ y : ℝ, ‖(f-u) y‖) ≤ δ := by
    apply (ENNReal.ofReal_le_ofReal_iff hδ.le).1
    rw [ofReal_integral_norm_eq_lintegral_enorm (hf.sub huI), ← eLpNorm_one_eq_lintegral_enorm]
    exact hApprox
  let F := fun x : ℝ => ∫ y : ℝ, f y * g (x-y)
  let U := fun x : ℝ => ∫ y : ℝ, u y * g (x-y)
  have hU : Continuous U := by
    have hUeq : U = (u ⋆[ContinuousLinearMap.mul ℝ ℝ, (volume : Measure ℝ)] g) := by
      funext x
      exact convolution_mul.symm
    rw [hUeq]
    exact hucomp.continuous_convolution_left (μ := (volume : Measure ℝ))
      (ContinuousLinearMap.mul ℝ ℝ) huC hg.locallyIntegrable
  have hdiff (z : ℝ) : dist (F z) (U z) ≤ ε/4 := by
    rw [dist_eq_norm]
    dsimp [F, U]
    rw [← integral_sub (mulInt hf hg C hC hgB z) (mulInt huI hg C hC hgB z)]
    have hfU : Integrable (f-u) volume := hf.sub huI
    calc
      _ = ‖∫ y : ℝ, (f-u) y * g (z-y)‖ := by simp only [Pi.sub_apply, sub_mul, Real.norm_eq_abs]
      _ ≤ ∫ y : ℝ, C * ‖(f-u) y‖ := by
        apply norm_integral_le_of_norm_le (hfU.norm.const_mul C)
        exact ae_of_all _ fun y => by
          rw [norm_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_left (hgB _) (norm_nonneg _)
      _ ≤ C * δ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hApproxR hC
      _ ≤ ε / 4 := by
        dsimp [δ]
        have hden : 0 < 4*(C+1) := by linarith
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hden).2
        nlinarith
  obtain ⟨r, hr, hu⟩ := Metric.continuousAt_iff.1 hU.continuousAt (ε/2) (by positivity)
  refine ⟨r, hr, fun y hy => ?_⟩
  have htri := dist_triangle (F y) (U y) (F x)
  have htri' := dist_triangle (U y) (U x) (F x)
  rw [dist_comm (U x) (F x)] at htri'
  linarith [hdiff x, hdiff y, hu hy]

theorem solution (f g : ℝ → ℝ) (hf : Integrable f volume) (hg : Integrable g volume)
    (hfB : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ y, δ ≤ y → ‖f y‖ ≤ C)
    (hgB : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ y, δ ≤ y → ‖g y‖ ≤ C) :
    ContinuousOn (fun x : ℝ => ∫ y : ℝ, f y * g (x-y)) (Ioi (0 : ℝ)) ∧
    (∀ x : ℝ, 0 < x → Integrable (fun y => f y * g (x-y)) volume) := by
  have hlocal (δ : ℝ) (hδ : 0 < δ) :
      ContinuousOn (fun x : ℝ => ∫ y : ℝ, f y * g (x-y)) (Ioi (2*δ)) ∧
      (∀ x : ℝ, 2*δ < x → Integrable (fun y => f y * g (x-y)) volume) := by
    let f₁ := (Iio δ).indicator f
    let f₂ := (Ici δ).indicator f
    let g₂ := (Ici δ).indicator g
    have hf₁ : Integrable f₁ volume := hf.indicator measurableSet_Iio
    have hf₂ : Integrable f₂ volume := hf.indicator measurableSet_Ici
    have hg₂ : Integrable g₂ volume := hg.indicator measurableSet_Ici
    obtain ⟨Cf, hCf, hCfB⟩ := hfB δ hδ
    obtain ⟨Cg, hCg, hCgB⟩ := hgB δ hδ
    have hBf (y : ℝ) : ‖f₂ y‖ ≤ Cf := by
      by_cases hy : y ∈ Ici δ
      · rw [show f₂ y = f y from indicator_of_mem hy _]
        exact hCfB y hy
      · simpa [f₂, indicator_of_notMem hy] using hCf
    have hBg (y : ℝ) : ‖g₂ y‖ ≤ Cg := by
      by_cases hy : y ∈ Ici δ
      · rw [show g₂ y = g y from indicator_of_mem hy _]
        exact hCgB y hy
      · simpa [g₂, indicator_of_notMem hy] using hCg
    let A := fun x : ℝ => ∫ y : ℝ, f₂ y * g (x-y)
    let B := fun x : ℝ => ∫ y : ℝ, f₁ y * g₂ (x-y)
    have hAi (x : ℝ) : Integrable (fun y => f₂ y * g (x-y)) volume := by
      simpa only [sub_sub_cancel, mul_comm] using (mulInt hg hf₂ Cf hCf hBf x).comp_sub_left x
    have hBi (x : ℝ) : Integrable (fun y => f₁ y * g₂ (x-y)) volume :=
      mulInt hf₁ hg₂ Cg hCg hBg x
    have hAc : Continuous A := by
      have h := boundedConvolutionContinuous g f₂ hg hf₂ Cf hCf hBf
      refine h.congr ?_
      intro x
      simpa only [A, sub_sub_cancel, mul_comm] using
        (integral_sub_left_eq_self (fun y : ℝ => f₂ y * g (x-y)) (volume : Measure ℝ) x)
    have hBc : Continuous B := boundedConvolutionContinuous f₁ g₂ hf₁ hg₂ Cg hCg hBg
    have hpt (x : ℝ) (hx : 2*δ < x) (y : ℝ) :
        f y * g (x-y) = f₂ y * g (x-y) + f₁ y * g₂ (x-y) := by
      by_cases hy : y < δ
      · have hy' : y ∉ Ici δ := not_le.mpr hy
        have hxy : x-y ∈ Ici δ := by
          change δ ≤ x-y
          linarith
        rw [show f₂ y = 0 from indicator_of_notMem hy' _, zero_mul, zero_add,
            show f₁ y = f y from indicator_of_mem (show y ∈ Iio δ from hy) _,
            show g₂ (x-y) = g (x-y) from indicator_of_mem hxy _]
      · have hy' : y ∈ Ici δ := le_of_not_gt hy
        rw [show f₂ y = f y from indicator_of_mem hy' _,
            show f₁ y = 0 from indicator_of_notMem (show y ∉ Iio δ from hy) _, zero_mul, add_zero]
    refine ⟨(hAc.add hBc).continuousOn.congr ?_, ?_⟩
    · intro x hx
      change _ = A x + B x
      simp_rw [hpt x hx]
      exact integral_add (hAi x) (hBi x)
    · intro x hx
      simp_rw [hpt x hx]
      exact (hAi x).add (hBi x)
  constructor
  · intro x hx
    let δ := x / 3
    have hp : 0 < x := hx
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hxo : 2*δ < x := by dsimp [δ]; linarith
    exact ((((hlocal δ hδ).1 x hxo).continuousAt (Ioi_mem_nhds hxo))).continuousWithinAt
  · intro x hx
    let δ := x / 3
    have hδ : 0 < δ := by dsimp [δ]; positivity
    exact (hlocal δ hδ).2 x (by dsimp [δ]; linarith)


