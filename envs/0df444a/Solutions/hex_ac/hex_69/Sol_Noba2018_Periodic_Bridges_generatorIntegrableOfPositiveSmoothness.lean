-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.generatorIntegrableOfPositiveSmoothness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:34:26.732597+00:00
-- url     : https://prove2.me/submissions/86f6ebfc-8d9b-4713-9692-ebf06a82b24c

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f6.hex_36.Thm_Noba2018_Periodic_averaged_generator_jump_integrable_on_product
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ)
    (hZero : ∀ t < 0, f t = 0) (hCont : ContinuousOn f (Ici 0))
    (hSmooth : KLP2012.SufficientlySmooth L f) :
    ∀ x > 0, L.GeneratorIntegrable f x := by
  classical
  intro x hx
  have hf : Measurable f := by
    have H := hCont.measurable_piecewise (g:=fun _ : ℝ => (0 : ℝ))
      continuousOn_const measurableSet_Ici
    have he : (Ici (0 : ℝ)).piecewise f (fun _ => 0) = f := by
      funext y
      by_cases hy : y ∈ Ici (0 : ℝ)
      · exact piecewise_eq_of_mem _ _ _ hy
      · rw [piecewise_eq_of_notMem _ _ _ hy,hZero y (lt_of_not_ge hy)]
    rwa [he] at H
  let ν := L.ν.restrict (Iio (0 : ℝ))
  haveI : SigmaFinite L.ν := avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields L
  let μ : Measure ℝ := .dirac 0
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hs : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 0 := by
    simp [μ,ae_dirac_eq]
  have H := averaged_generator_jump_integrable_on_product L μ 0 0 x le_rfl hs
    (by simpa using hx) f hf hZero hCont hSmooth
  change Integrable (fun p : ℝ × ℝ => SpectrallyNegativeLevy.generatorIntegrand f (x+p.1) p.2)
    (μ.prod ν) at H
  have he := ((integrable_prod_iff H.aestronglyMeasurable).1 H).1
  change Integrable (SpectrallyNegativeLevy.generatorIntegrand f x) ν
  simpa [μ,ae_dirac_eq] using he
