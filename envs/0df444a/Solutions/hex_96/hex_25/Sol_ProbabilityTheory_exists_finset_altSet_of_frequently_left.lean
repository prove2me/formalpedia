-- Prove2me | solution 1 for ProbabilityTheory.exists_finset_altSet_of_frequently_left
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:32:36.818534+00:00
-- url     : https://prove2.me/submissions/266c5813-af07-4cae-baf5-44134c924852

import Definitions.hex_a2.hex_ca.Def_SourceProof_508ec77fff0a932e6d7b0fe7
import Definitions.hex_26.hex_06.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F003_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran, Rémy Degenne
-/

/-! # Maximal inequality for real quasimartingales -/


open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {i : ι}

section Bridge

variable {F : Finset ι} {t : ι} {k l : ℕ}

end Bridge

/-! ### Upcrossing and alternation bounds along finite time sets -/

section UpcrossingBound

variable {a b : ℝ} {t : ι} {F : Finset ι} {m : ℕ}

end UpcrossingBound

/-! ### Selection of alternating tuples from frequent oscillation -/



variable [TopologicalSpace ι] [OrderTopology ι]

variable {T : Set ι} {x d : ι} {a b : ℝ} {ω : Ω}

theorem solution
    (hfa : ∃ᶠ s in 𝓝[T ∩ Set.Iio x] x, X s ω < a)
    (hfb : ∃ᶠ s in 𝓝[T ∩ Set.Iio x] x, b < X s ω) (m : ℕ) :
    ∃ F : Finset ι, ↑F ⊆ T ∩ Set.Iio x ∧ ω ∈ altSet X F a b m := by
  first
  | exact Prove2MeSourceProof.h_508ec77fff0a932e6d7b0fe7
  | apply Prove2MeSourceProof.h_508ec77fff0a932e6d7b0fe7 <;> assumption
