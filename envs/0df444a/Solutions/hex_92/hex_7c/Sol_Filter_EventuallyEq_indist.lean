-- Prove2me | solution 1 for Filter.EventuallyEq.indist
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:04:18.604081+00:00
-- url     : https://prove2.me/submissions/4a23a400-4f83-42ad-bcd0-be60377ebc55

import Definitions.hex_3a.hex_f9.Def_SourceProof_ba8908e0348cad4827c071b4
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

theorem solution (h : (fun ω t ↦ X t ω) =ᵐ[P] (fun ω t ↦ Y t ω)) :
    X ≡ᵐ[P] Y := by
  first
  | exact Prove2MeSourceProof.h_ba8908e0348cad4827c071b4
  | apply Prove2MeSourceProof.h_ba8908e0348cad4827c071b4 <;> assumption
