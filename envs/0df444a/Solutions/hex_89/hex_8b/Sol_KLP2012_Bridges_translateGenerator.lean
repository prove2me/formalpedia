-- Prove2me | solution 1 for KLP2012.Bridges.translateGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:00:11.939408+00:00
-- url     : https://prove2.me/submissions/b87544ac-67bf-48b4-b005-65dc825f2f95

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q b s : ℝ) (f : ℝ → ℝ) :
    let g := fun z=>f (z-b)
    (L.GeneratorIntegrable g (b+s) ↔ L.GeneratorIntegrable f s) ∧
    discountedGenerator L q g (b+s) = discountedGenerator L q f s := by
  intro g
  have hp : b+s-b=s := by ring
  have hE : SpectrallyNegativeLevy.generatorIntegrand g (b+s) =
      SpectrallyNegativeLevy.generatorIntegrand f s := by
    funext z
    unfold SpectrallyNegativeLevy.generatorIntegrand
    dsimp [g]
    rw [deriv_comp_sub_const,hp,show b+s+z-b=s+z by ring]
  constructor
  · unfold SpectrallyNegativeLevy.GeneratorIntegrable
    rw [hE]
  · unfold discountedGenerator SpectrallyNegativeLevy.generator
    rw [hE]
    simp only [g,iteratedDeriv_comp_sub_const,deriv_comp_sub_const,hp]
