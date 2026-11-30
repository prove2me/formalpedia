-- Prove2me | solution 1 for ProbabilityTheory.Indistinguishable.ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:17:20.672273+00:00
-- url     : https://prove2.me/submissions/b206d8a0-5b72-466e-9c73-76336c4cb937

import Definitions.hex_23.hex_89.Def_SourceProof_4a9b239e53ad8f8a45b491f1_BM8fd8dc52
import Definitions.hex_b1.hex_25.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F000

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!

# Indistinguishability of processes

In Mathlib, `E`-valued stochastic processes over a probability space `Ω` and indexed by a type `ι`
are represented as a family of `E`-valued random variables `X : ι → Ω → E` rather than as an
`ι → E`-valued random variable, following the convention on paper.

Two stochastic processes are said to be *indistinguishable* if they are almost everywhere equal
as `ι → E`-valued random variable, i.e. `(fun ω t ↦ X t ω) =ᵐ[P] (fun ω t ↦ Y t ω)`. This spelling
creates a lot of friction when manipulating indistinguishable processes, making it harder to use
for instance the `gcongr` tactic.

In this file we introduce a predicate `Indistinguishable P X Y`, denoted `X ≡ᵐ[P] Y`, which states
that `∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω`. The symbol `≡` can be typed with `\==`.

The recommended spelling for `Indistinguishable` in names is `indist`.

-/

public section

open MeasureTheory

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y Z : ι → Ω → E}

open ProbabilityTheory.Indistinguishable

theorem solution (h : X ≡ᵐ[P] Y) : (fun ω t ↦ X t ω) =ᵐ[P] (fun ω t ↦ Y t ω) := by
  first
  | exact Prove2MeSourceProof.h_4a9b239e53ad8f8a45b491f1
  | apply Prove2MeSourceProof.h_4a9b239e53ad8f8a45b491f1 <;> assumption
