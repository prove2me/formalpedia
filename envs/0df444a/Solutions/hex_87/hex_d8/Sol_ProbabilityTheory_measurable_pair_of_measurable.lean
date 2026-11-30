-- Prove2me | solution 1 for ProbabilityTheory.measurable_pair_of_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:20:02.669141+00:00
-- url     : https://prove2.me/submissions/21383e5d-c3c2-4055-b0b6-f11080105e76

import Definitions.hex_89.hex_37.Def_SourceProof_4f8d4f4f5a91366834597732
import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52
import Definitions.hex_d0.hex_46.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Order.CompleteLattice.Group
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Topology.EMetricSpace.PairReduction

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Stochastic processes satisfying the Kolmogorov condition

-/


open MeasureTheory Metric
open scoped ENNReal NNReal Finset

section Aux

end Aux

open ProbabilityTheory

variable {T Ω E : Type*} [PseudoEMetricSpace T] {mΩ : MeasurableSpace Ω}
  [PseudoEMetricSpace E]
  {p q : ℝ} {M : ℝ≥0} {P : Measure Ω} {X : T → Ω → E}



variable [MeasurableSpace E] [BorelSpace E]

omit [PseudoEMetricSpace T] in
theorem solution [SecondCountableTopology E] (hX : ∀ s, Measurable (X s))
    (s t : T) :
    Measurable[_, borel (E × E)] (fun ω ↦ (X s ω, X t ω)) := by
  first
  | exact Prove2MeSourceProof.h_4f8d4f4f5a91366834597732
  | apply Prove2MeSourceProof.h_4f8d4f4f5a91366834597732 <;> assumption
