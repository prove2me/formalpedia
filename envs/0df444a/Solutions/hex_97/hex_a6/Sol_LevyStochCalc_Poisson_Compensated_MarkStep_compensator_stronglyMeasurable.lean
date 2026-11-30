-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.MarkStep.compensator_stronglyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:18:32.362018+00:00
-- url     : https://prove2.me/submissions/d5cf95d7-b780-4824-8092-ec52748a316c

import Definitions.hex_c4.hex_ef.Def_SourceProof_f2a2eeccf86b41fdc8b6fb29

import Definitions.hex_ed.hex_17.Def_LevyStochCalc_Poisson_CompensatedQuadVar_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The quadratic-variation martingale of the compensated integral

For an adapted mark-step integrand `G`, the compensated square
`t ↦ (∫_0^t ∫_E G dÑ)² − ∫_0^t ∫_E G(u, e)² ν(de) du` is a martingale on the natural
filtration: the increment isometries of `MarkStep` give the set-level identity required by
`LevyStochCalc.Martingale.martingale_sq_sub_of_setIntegral`. The compensated square of the
`L²` integral process is then the `L¹`-limit of the stage compensated squares.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]

namespace MarkStep

variable {ν : Measure E} [SigmaFinite ν] {P : Measure Ω} [IsProbabilityMeasure P]
  {g : TimeGrid} (N : PoissonRandomMeasure P ν) (G : MarkStep Ω E ν g)
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} (hℱ : IsPoissonFiltration N ℱ)

theorem _root_.solution (hG : G.Adapted ℱ) (t : ℝ) :
    @StronglyMeasurable Ω ℝ _ (ℱ t) (G.compensator t) := by
  first
  | exact Prove2MeSourceProof.h_f2a2eeccf86b41fdc8b6fb29
  | apply Prove2MeSourceProof.h_f2a2eeccf86b41fdc8b6fb29 <;> assumption

