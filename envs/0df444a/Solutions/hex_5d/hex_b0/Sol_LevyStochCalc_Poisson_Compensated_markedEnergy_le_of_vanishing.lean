-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.markedEnergy_le_of_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:33:19.229582+00:00
-- url     : https://prove2.me/submissions/42f2e3f2-0576-4cb0-87f4-3968b7a942dd

import Definitions.hex_ed.hex_7c.Def_SourceProof_5fad5a5e72ace6c4e33f3a33

import Definitions.hex_05.hex_dc.Def_LevyStochCalc_Poisson_CompensatedIntegrandComplete_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Completeness of the marked integrands

The marked energy of an integrand over a horizon is the square of its `L²`-seminorm for the
product of the sample measure, Lebesgue measure on the horizon and the mark measure. That space is
complete, so an energy-Cauchy sequence of admissible marked integrands has a limit; a pointwise
`limsup` along an almost-everywhere convergent subsequence provides a genuinely progressively
measurable representative of it.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

omit [IsProbabilityMeasure P] [SigmaFinite ν] in

theorem _root_.solution {φ : Ω → ℝ → E → ℝ} {T : ℝ}
    (hz : ∀ ω s e, s ∉ Set.Icc (0 : ℝ) T → φ ω s e = 0) (T' : ℝ) :
    markedEnergy P ν T' φ ≤ markedEnergy P ν T φ := by
  first
  | exact Prove2MeSourceProof.h_5fad5a5e72ace6c4e33f3a33
  | apply Prove2MeSourceProof.h_5fad5a5e72ace6c4e33f3a33 <;> assumption

