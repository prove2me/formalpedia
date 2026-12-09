-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4LevyPositiveIncrementIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:02:17.653753+00:00
-- url     : https://prove2.me/submissions/714414ef-cad6-4079-aca8-ca0ba4c84b5b

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Bellman finiteness needs only the positive increment moment, which
follows from the Lévy exponential moment without any first-moment
assumption on the total increment. -/

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (h : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (max 0 (L.X h ω)) ∂P) < ⊤ := by
  have hI := (L.laplace h 1 zero_le_one).1
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hI.lintegral_lt_top
  apply ENNReal.ofReal_le_ofReal
  rw [one_mul]
  exact max_le (Real.exp_pos _).le (by linarith [Real.add_one_le_exp (L.X h ω)])
#print axioms solution
