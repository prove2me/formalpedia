-- Prove2me | solution 1 for Finset.sup_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:04:24.551859+00:00
-- url     : https://prove2.me/submissions/19b12b92-49ba-4eec-95b1-66ad565dfe7b

import Definitions.hex_ec.hex_81.Def_SourceProof_ce40703febd5076993cc89ae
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

theorem solution {α β : Type*} [AddCommMonoid β] [LinearOrder β] [OrderBot β]
    [IsOrderedAddMonoid β] (s : Finset α) (f : α → β) (hfs : ∀ i ∈ s, 0 ≤ f i) :
    s.sup f ≤ ∑ a ∈ s, f a := by
  first
  | exact Prove2MeSourceProof.h_ce40703febd5076993cc89ae
  | apply Prove2MeSourceProof.h_ce40703febd5076993cc89ae <;> assumption
