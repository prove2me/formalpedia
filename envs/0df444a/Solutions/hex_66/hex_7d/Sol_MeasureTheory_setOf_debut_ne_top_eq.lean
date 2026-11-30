-- Prove2me | solution 1 for MeasureTheory.setOf_debut_ne_top_eq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:15:06.474847+00:00
-- url     : https://prove2.me/submissions/e9e540ad-324e-4321-80bb-2ed1f8bf3a25

import Definitions.hex_97.hex_4d.Def_SourceProof_a2996327ebc6fc1febfb0791
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001

/-
Copyright (c) 2025 Lorenzo Luccioli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Luccioli, Rémy Degenne
-/

/-!
# The debut of a set

The debut after `n` of a set `E ⊆ ι × Ω` is the random time `ω ↦ inf {t ≥ n | (t, ω) ∈ E}`.

## Main definitions

* `MeasureTheory.debut E n`: the debut of `E` after `n`.
* `MeasureTheory.ProgMeasurableSet E 𝓕`: the set `E` is progressively measurable for the
  filtration `𝓕`.

## Main statements

* `MeasureTheory.IsPavingAnalytic.nullMeasurable_debut`: the debut of an analytic set is
  null-measurable with respect to any s-finite measure.
* `MeasureTheory.isStoppingTime_debut`: **debut theorem**. The debut of a progressively measurable
  set is a stopping time, for a filtration that is right-continuous and complete with respect to an
  s-finite measure.
* `MeasureTheory.IsStronglyProgressive.isStoppingTime_hittingAfter`: the hitting time of a
  measurable set by a progressively measurable process is a stopping time, under the same
  assumptions on the filtration.

## Implementation notes

We follow the implementation of hitting times in `Mathlib.Probability.Process.HittingTime`.
The debut has values in `WithTop ι`, ensuring that it is always well-defined.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/


open Filter
open scoped ENNReal NNReal Topology

open MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}





variable [ConditionallyCompleteLinearOrder ι] {E : Set (ι × Ω)} {n t : ι} {ω : Ω}

variable (E n) in
theorem solution :
    {ω | debut E n ω ≠ ⊤} = Prod.snd '' (E ∩ (Set.Ici n ×ˢ .univ)) := by
  first
  | exact Prove2MeSourceProof.h_a2996327ebc6fc1febfb0791
  | apply Prove2MeSourceProof.h_a2996327ebc6fc1febfb0791 <;> assumption
