-- Prove2me | solution 1 for MeasureTheory.uniformIntegrable_of_eLpNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:20:09.587965+00:00
-- url     : https://prove2.me/submissions/e67cf4cd-1dfe-4fe3-aec0-4ea28953fa50

import Definitions.hex_9e.hex_a2.Def_SourceProof_e798765100e26af6af4b439e
import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightLim

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Uniform integrability

-/

public section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory



variable {ι κ Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}


theorem solution {X : ι → Ω → E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasure μ] (p q : ℝ≥0∞) (hp : q < p) (hq : 1 ≤ q) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hX2_source : ∀ i, Convexity.sourceELpNorm (X i) p μ ≤ C) :
    UniformIntegrable X q μ := by
  first
  | exact Prove2MeSourceProof.h_e798765100e26af6af4b439e
  | apply Prove2MeSourceProof.h_e798765100e26af6af4b439e <;> assumption
