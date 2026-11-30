-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.MarkedHorizonIntegrand.integral_mean_zero
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:10:51.354941+00:00
-- url     : https://prove2.me/submissions/9825d256-ed9e-42e9-8da0-88980af1d5b0

import Definitions.hex_34.hex_08.Def_SourceProof_454d3940367616169eae66cb

import Definitions.hex_cf.hex_0d.Def_LevyStochCalc_Poisson_CompensatedRange_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The range of the compensated Poisson integral on a horizon

A marked integrand supported in `[0, T]`, jointly and progressively measurable and of finite
energy, is admissible for the compensated integral up to `T`. Such integrands are closed under
sums and scalar multiples, and the integral is additive and homogeneous on them, so their
integrals form a submodule of `L²`. The isometry of differences carries an energy-Cauchy sequence
of integrands to an `L²`-Cauchy sequence of integrals, so that submodule is closed.
-/

namespace LevyStochCalc.Poisson.Compensated

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

section Progressive

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

end Progressive

namespace MarkedHorizonIntegrand

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}

section Integral

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}
  (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν) (hℱ : IsPoissonFiltration N ℱ)

theorem _root_.solution (hT : 0 ≤ T) (G : MarkedHorizonIntegrand P ν ℱ T) :
    ∫ ω, G.integral N hℱ ω ∂P = 0 := by
  first
  | exact Prove2MeSourceProof.h_454d3940367616169eae66cb
  | apply Prove2MeSourceProof.h_454d3940367616169eae66cb <;> assumption

