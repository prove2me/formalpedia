-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.smoothCompactGeneratorIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:55:10.683786+00:00
-- url     : https://prove2.me/submissions/d79f3023-f890-4e76-8fce-7d1c267fc6c8

import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w) (A : ℝ) (hA : 0 ≤ A)
    (hleft : ∀ y ≤ -A, w y = 0) :
    ∀ x : ℝ, L.GeneratorIntegrable w x := by
  intro x
  let R := max A |x|
  let g (t : ℝ) := w (t-(R+1))
  have hR : 0 ≤ R := hA.trans (le_max_left _ _)
  have hg : ContDiff ℝ 2 g := hw.comp (contDiff_id.sub contDiff_const)
  have hgz : ∀ t < 0, g t = 0 := by
    intro t ht
    exact hleft _ (by have := le_max_left A |x|; dsimp [R]; linarith)
  have hxc : x+R+1 ∈ Icc (1 : ℝ) (2*R+1) := by
    have H := abs_le.mp (le_max_right A |x|)
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  have H := Noba2018.Periodic.generator_integrand_negative_compact_envelope g hgz
    hg.continuous.continuousOn 1 (2*R+1) (by norm_num) (by linarith)
    (hg.of_le (by norm_num)).contDiffOn 2 (Or.inr rfl) (fun _ => hg.contDiffOn)
  obtain ⟨C,hC,hCB⟩ := H
  have hx : x+R+1-(R+1) = x := by ring
  have hxz (z : ℝ) : x+R+1+z-(R+1) = x+z := by ring
  have hd : deriv g (x+R+1) = deriv w x := by
    -- Match the source point of the differentiable payoff to the translated point.
    have H' := ((hw.differentiable (by norm_num) (x+R+1-(R+1))).hasDerivAt.comp (x+R+1)
      ((hasDerivAt_id' (x+R+1)).sub_const (R+1)))
    simpa only [g,Function.comp_def,hx,mul_one] using H'.deriv
  let J := SpectrallyNegativeLevy.generatorIntegrand w x
  have hJ : Measurable J := by
    unfold J SpectrallyNegativeLevy.generatorIntegrand
    exact (((hw.continuous.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).sub
      ((measurable_const.mul measurable_id).mul (measurable_const.indicator measurableSet_Ioo)))
  change Integrable J (L.ν.restrict (Iio (0 : ℝ)))
  refine ((levyWeight_integrable L).integrableOn (s := Iio (0 : ℝ))).const_mul C |>.mono'
    hJ.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Iio] with z hz
  have h := hCB (x+R+1) hxc z hz
  simpa only [SpectrallyNegativeLevy.generatorIntegrand, J,g,hx,hxz,hd,sq_abs] using h
