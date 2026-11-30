-- Prove2me | solution 1 for MeasureTheory.Filtration.stoppedValue_u0027__of_eq_top_p2m_9b49616e0fda
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:23:10.21907+00:00
-- url     : https://prove2.me/submissions/e907a44b-292a-42cb-9a81-0e71c1260b6c

import Definitions.hex_2c.hex_40.Def_BrownianMotion_Auxiliary_StoppedValue_F000
import Mathlib.Tactic


/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!

# Stopped value of a stochastic process

In mathlib, given a stochastic process `X : ι → Ω → E` and `τ : Ω → WithTop ι` a stopping time,
we define `stoppedValue X τ ω` as `X (τ ω)` if `τ ω ≠ ⊤`, and an arbitrary value otherwise.
This is not well suited in a number of context where `X` converges almost surely at infinity,
and we would expect the stopped value to be equal to the limit random variable when `τ ω = ⊤`
(this is for example true if `X` is a uniformly integrable martingale).

This limit process is always defined in mathlib as `𝓕.limitProcess X P`, with a default value
when it does not make sense. In this file we define `𝓕.stoppedValue' X τ P ω` to be equal
to `X (τ ω)` if `τ ω ≠ ⊤`, and `𝓕.limitProcess X P ω` otherwise.

-/

section

open MeasureTheory

open MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X Y : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} {t : ι}

open MeasureTheory.Filtration



/-! ### Definition of the stopped value -/

variable [TopologicalSpace E] [Zero E] [Preorder ι] {𝓕 : Filtration ι mΩ}

@[simp]
theorem _root_.solution (hτ : τ ω = ⊤) :
    𝓕.stoppedValue' X τ P ω = 𝓕.limitProcess X P ω  := by
  simp [MeasureTheory.Filtration.stoppedValue', hτ]


