-- Prove2me | solution 2 for ProbabilityTheory.lintegral_sup_rpow_edist_cover_of_dist_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:46:46.807058+00:00
-- url     : https://prove2.me/submissions/0ad965b1-18b2-4774-9fc8-e48cc24c0c8f

import Definitions.hex_9d.hex_0b.Def_SourceProof_a11753449581d4826f8faa34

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

section Measurability

variable [MeasurableSpace E] [BorelSpace E]

end Measurability



variable {J : Set T}

theorem solution     (hX : IsAEKolmogorovProcess X P p q M) {C : Finset T} {ε : ℝ≥0}
    (hC_card : #C = coveringNumber ε J)
    {c : ℝ≥0∞} :
    ∫⁻ ω, ⨆ (s : C) (t : { t : C // edist s t ≤ c}), edist (X s ω) (X t ω) ^ p ∂P
      ≤ 2 ^ (p + 1) * M * (2 * c * Nat.log2 (coveringNumber ε J).toNat) ^ q
        * coveringNumber ε J := by
  first
  | exact Prove2MeSourceProof.h_a11753449581d4826f8faa34
  | apply Prove2MeSourceProof.h_a11753449581d4826f8faa34 <;> assumption

