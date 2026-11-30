-- Prove2me | solution 1 for AvramDividend.Classical.levy_finiteStopping_negative_near_zero_of_grid
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-26T11:59:51.066209+00:00
-- url     : https://prove2.me/submissions/3c3f38fb-3a3d-4307-a925-efa45dfc8036

import Mathlib.Probability.Process.Stopping
import Theorems.hex_84.hex_0b.Thm_AvramDividend_Classical_levy_wholePath_measurable
import Theorems.hex_e3.hex_98.Thm_AvramDividend_Classical_levy_finiteStopping_ae_negative_near_zero_of_grid

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (τ : Ω → ℝ≥0)
    (hτ : ∀ s : ℝ≥0, MeasurableSet[𝓕 s] {ω : Ω | τ ω ≤ s})
    (hstop : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)))
    (times horizons : ℕ → ℝ≥0)
    (hcofinal : ∀ ε : ℝ≥0, 0 < ε → ∃ n : ℕ, horizons n ≤ ε)
    (hGridAE : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ m : ℕ,
      times m < horizons n ∧ X.X (times m) ω < 0) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      ∃ s : ℝ≥0, s < ε ∧
        X.X (τ ω + s) ω - X.X (τ ω) ω < 0 := by
  exact levy_finiteStopping_ae_negative_near_zero_of_grid
    X τ hτ hstop (levy_wholePath_measurable X)
    times horizons hcofinal hGridAE
