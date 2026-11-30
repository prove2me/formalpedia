-- Prove2me | solution 1 for AvramDividend.Classical.avram_gledger138_original_zerojump_physical_discounted_generator_Taylor_cell_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-11T19:05:54.507195+00:00
-- url     : https://prove2.me/submissions/ea4c9ceb-341e-437f-99f8-985eb33a6ea1

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_48.hex_98.Thm_AvramDividend_Classical_avram_gledger79_original_gaussian_cell_discount_taylor_identity
import Theorems.hex_03.hex_8e.Thm_AvramDividend_Classical_avram_p4_f11_zero_jump_generator_eq_gaussian_drift
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hν : X.ν = 0)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (w : ℝ → ℝ) (q : ℝ)
    (ω : Ω) (s t : ℝ≥0) :
    let δ : ℝ := ((t - s : ℝ≥0) : ℝ)
    let E : ℝ := Real.exp (-(q * (s : ℝ)))
    let F : ℝ := Real.exp (-(q * (t : ℝ)))
    let y : ℝ := x + X.X s ω - rightLimit D s ω
    let Z : ℝ := x + X.X t ω - rightLimit D s ω
    let z : ℝ := X.X t ω - X.X s ω - δ * X.c
    ((F - E) * w y + F * (w Z - w y)) -
      E * (deriv w y * z + (iteratedDeriv 2 w y / 2) * (z ^ 2 - δ * X.σ ^ 2)) -
      δ * E * (X.generator w y - q * w y) =
    (F - E + q * δ * E) * w y +
      (F - E) * (w Z - w y) +
      E * (w Z - w y - deriv w y * (z + X.c * δ) -
        (iteratedDeriv 2 w y / 2) * (z + X.c * δ) ^ 2) +
      E * iteratedDeriv 2 w y * (X.c * δ * z + X.c ^ 2 * δ ^ 2 / 2) := by
  dsimp only
  rw [avram_p4_f11_zero_jump_generator_eq_gaussian_drift X hν w]
  convert avram_gledger79_original_gaussian_cell_discount_taylor_identity
    (Real.exp (-(q * (s : ℝ)))) (Real.exp (-(q * (t : ℝ))))
    (w (x + X.X s ω - rightLimit D s ω))
    (w (x + X.X t ω - rightLimit D s ω))
    (deriv w (x + X.X s ω - rightLimit D s ω))
    (iteratedDeriv 2 w (x + X.X s ω - rightLimit D s ω))
    X.c (X.X t ω - X.X s ω - (((t - s : ℝ≥0) : ℝ) * X.c))
    ((t - s : ℝ≥0) : ℝ) (X.σ ^ 2) q using 1 <;> ring
