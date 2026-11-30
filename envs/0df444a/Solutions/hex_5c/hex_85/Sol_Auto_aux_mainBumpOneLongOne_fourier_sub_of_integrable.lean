-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongOne_fourier_sub_of_integrable
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:57:58.94843+00:00
-- url     : https://prove2.me/submissions/53cad143-4e80-411f-9637-a587ce2138d3

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦ ((f x - g x : ℝ) : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ ↦ (f x : ℂ)) xi -
        FourierTransform.fourier (fun x : ℝ ↦ (g x : ℂ)) xi := by
  have hI : ∀ h : ℝ → ℝ, Integrable h →
      Integrable (fun v : ℝ => Real.fourierChar (-(v * xi)) • ((h v : ℝ) : ℂ)) := by
    intro h hh
    have c : Continuous fun v : ℝ => Real.fourierChar (-(v * xi)) :=
      Real.continuous_fourierChar.comp (by fun_prop)
    have hh' : Integrable (fun v => ((h v : ℝ) : ℂ)) := hh.ofReal
    refine Integrable.mono' hh'.norm (c.aestronglyMeasurable.smul hh'.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v => ?_)
    simp [Circle.norm_smul]
  rw [Real.fourier_real_eq, Real.fourier_real_eq, Real.fourier_real_eq, ← integral_sub (hI f hf) (hI g hg)]
  congr 1; funext v
  push_cast
  rw [smul_sub]
