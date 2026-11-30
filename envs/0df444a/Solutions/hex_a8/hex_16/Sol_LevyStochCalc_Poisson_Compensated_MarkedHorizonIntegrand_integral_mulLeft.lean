-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.MarkedHorizonIntegrand.integral_mulLeft
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:05:37.063132+00:00
-- url     : https://prove2.me/submissions/a4c0237f-592b-4142-b041-5fc8fa2aa024

import Definitions.hex_78.hex_01.Def_SourceProof_f2734a4bc0d51d1dd6733e48

import Definitions.hex_9a.hex_99.Def_LevyStochCalc_Poisson_CompensatedPullOut_F002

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

end Vanishing

section Weighted

namespace MarkedHorizonIntegrand

variable {T : ℝ}

variable (N : PoissonRandomMeasure P ν) (hℱ : IsPoissonFiltration N ℱ)

theorem _root_.solution (hT : 0 < T) (G : MarkedHorizonIntegrand P ν ℱ T) {a : ℝ} (ha : 0 ≤ a)
    (haT : a ≤ T) (hGa : ∀ ω s e, s ≤ a → G.toFun ω s e = 0) {V : Ω → ℝ}
    (hVm : StronglyMeasurable[ℱ a] V) {M : ℝ} (hVb : ∀ ω, |V ω| ≤ M) :
    (G.mulLeft hGa hVm hVb).integral N hℱ =ᵐ[P] fun ω => V ω * G.integral N hℱ ω := by
  first
  | exact Prove2MeSourceProof.h_f2734a4bc0d51d1dd6733e48
  | apply Prove2MeSourceProof.h_f2734a4bc0d51d1dd6733e48 <;> assumption

