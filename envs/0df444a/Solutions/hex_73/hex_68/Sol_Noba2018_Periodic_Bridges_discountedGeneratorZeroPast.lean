-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.discountedGeneratorZeroPast
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:55:17.950217+00:00
-- url     : https://prove2.me/submissions/6f12e69e-3834-4b34-8e2a-8750d5add5a9

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q x : ℝ)
    (f : ℝ → ℝ) (hf : ∀ y ≤ x, f y = 0)
    (h1 : deriv f x = 0) (h2 : L.σ = 0 ∨ iteratedDeriv 2 f x = 0) :
    L.GeneratorIntegrable f x ∧ discountedGenerator L q f x = 0 := by
  have H : EqOn (SpectrallyNegativeLevy.generatorIntegrand f x) (fun _ => 0) (Iio (0:ℝ)) := by
    intro z hz
    dsimp [SpectrallyNegativeLevy.generatorIntegrand]
    rw [hf x le_rfl,hf (x+z) (by linarith [show z < 0 from hz]),h1]
    simp
  refine ⟨?_,?_⟩
  · exact integrableOn_zero.congr_fun H.symm measurableSet_Iio
  · unfold discountedGenerator SpectrallyNegativeLevy.generator
    rw [setIntegral_congr_fun measurableSet_Iio H,integral_zero,h1,hf x le_rfl]
    rcases h2 with h|h <;> simp [h]
