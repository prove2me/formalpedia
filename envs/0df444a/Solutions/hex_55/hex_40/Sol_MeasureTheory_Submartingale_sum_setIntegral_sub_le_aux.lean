-- Prove2me | solution 1 for MeasureTheory.Submartingale.sum_setIntegral_sub_le_aux
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:06:00.779056+00:00
-- url     : https://prove2.me/submissions/4511c5e9-5584-4043-9295-44b931226b97

import Definitions.hex_a6.hex_22.Def_SourceProof_0f820bc682a87718b9b41fef
import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Notation

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Real quasimartingales -/


open MeasureTheory
open scoped Function ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ}

/-! ### Almost-sure regularity along countable time sets -/

-- todo: to be superceded by a more general `IsQuasimartingale`

/-! ### Martingales and submartingales are quasimartingales -/


theorem solution
    [SigmaFiniteFiltration μ 𝓕] (hX : Submartingale X 𝓕 μ) (A : ι × ι → Set Ω)
    (I : Finset (ι × ι)) :
    ∀ t, (∀ p ∈ I, p.1 ≤ p.2) → (∀ p ∈ I, MeasurableSet[𝓕 p.1] (A p)) →
      Set.PairwiseDisjoint ↑I (fun p : ι × ι ↦ Set.Ioc p.1 p.2 ×ˢ A p) →
      ∑ p ∈ I, (∫ ω in A p, X (min p.2 t) ω ∂μ - ∫ ω in A p, X (min p.1 t) ω ∂μ)
        ≤ μ[X t] - μ[X ⊥] := by
  first
  | exact Prove2MeSourceProof.h_0f820bc682a87718b9b41fef
  | apply Prove2MeSourceProof.h_0f820bc682a87718b9b41fef <;> assumption
