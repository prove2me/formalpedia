-- Prove2me | solution 1 for Convexity.sourceELpNorm_of_aestronglyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:17:17.360634+00:00
-- url     : https://prove2.me/submissions/4931a920-3e68-4a16-a2a3-1816a3784b7e

import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001


/-
# Lemmas on StdSimplex
-/


variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

open Convexity

open StdSimplex

open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]

theorem solution {α ε : Type*} [MeasurableSpace α]
    [ENorm ε] [TopologicalSpace ε] {f : α → ε} {p : ℝ≥0∞} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) :
    sourceELpNorm f p μ = MeasureTheory.eLpNorm f p μ := by
  simp [sourceELpNorm, hf]
