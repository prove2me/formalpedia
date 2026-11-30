-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.stochasticIntegral_ae_zero_of_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:07:25.556635+00:00
-- url     : https://prove2.me/submissions/80cc607e-eb03-4be5-b639-89f924738746

import Definitions.hex_15.hex_23.Def_SourceProof_1da9cef3cd7392595155fa63

import Definitions.hex_e5.hex_7c.Def_LevyStochCalc_Poisson_CompensatedPullOut_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Pulling a past weight inside a compensated integral

A bounded weight measurable at time `a` times the compensated integral of a marked integrand
vanishing up to `a` is the compensated integral of the weighted integrand. The identity is proved
in `L²`: the squared distance between the two sides expands, through the Itô–Lévy isometry and
the quadratic-variation martingale started at `a`, into a combination of weighted compensators
that cancels.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

section Vanishing

variable (N : PoissonRandomMeasure P ν) (hℱ : IsPoissonFiltration N ℱ) (φ : Ω → ℝ → E → ℝ)
  (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
  (hp : Probability.MarkedProgressivelyMeasurable ℱ φ)
  (hq : ∀ T : ℝ, 0 < T → markedEnergy P ν T φ < ⊤)

include hℱ in

theorem _root_.solution {a : ℝ} (ha : 0 ≤ a)
    (hφa : ∀ ω s e, s ≤ a → φ ω s e = 0) :
    stochasticIntegral N ℱ hℱ φ hm hp hq a =ᵐ[P] 0 := by
  first
  | exact Prove2MeSourceProof.h_1da9cef3cd7392595155fa63
  | apply Prove2MeSourceProof.h_1da9cef3cd7392595155fa63 <;> assumption

