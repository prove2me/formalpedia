-- Prove2me | solution 2 for Convexity.sourceELpNorm_of_aestronglyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:37:55.897492+00:00
-- url     : https://prove2.me/submissions/13e5d16b-c283-406a-a599-1c66c55a4eb8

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold sourceELpNorm; try unfold MeasureTheory.eLpNorm; first | fun_prop | continuity | measurability | simp_all | aesop)
