-- Prove2me | solution 1 for ProbabilityTheory.regularitySetRight_eq_biUnion_gt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:23:50.587306+00:00
-- url     : https://prove2.me/submissions/50416b4c-7b9f-42b0-b2cb-d0133ebe72d3

import Theorems.hex_4c.hex_39.Thm_ProbabilityTheory_mem_regularitySetRight_iff
import Theorems.hex_bb.hex_d1.Thm_ProbabilityTheory_regularitySetRight_eq_biUnion_lt
import Definitions.hex_17.hex_16.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModification_F001_BM8fd8dc52

/-
Copyright (c) 2026 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Rohit Manokaran, Rémy Degenne
-/

/-! # Cadlag modification of quasimartingales

We build right-continuous and càdlàg modifications of real quasimartingales.

The construction is done in two steps. First, for a process `X` and an antitone family of events
`R d` on which the paths of `X` along a countable dense set of times have left and right limits
before `d` (`IsRegularityFamily`), we define processes `rightContModifOf R X` and
`cadlagModifOf R X` from the right limits of `X`, and we prove their regularity and measurability
properties. That part applies to processes with values in a normed group.
Then, for a real quasimartingale `X`, the events `regularitySet T X d`, defined with the upcrossings
of `X`, are almost sure and give the modifications `rightContModifReal X` and `cadlagModifReal X`.

See the file `CadlagModificationBanach` for martingales with values in a Banach space. -/


open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

section UniformIntegrableAux

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

end UniformIntegrableAux

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}

section RegularitySet

variable {X : ι → Ω → ℝ}

section OrderBot

variable [OrderBot ι]

end OrderBot

variable [TopologicalSpace ι] [OrderTopology ι]

end RegularitySet

/-! ### Regularity families

A regularity family for a process `X` along a set of times `T` is an antitone family of events
`R d` such that on `R d`, the path of `X` along `T` has left and right limits at all times
before `d`. The main example is `regularitySet T X` for a real process `X`.

From such a family we define the events `regularitySetRight T R d`, on which the paths are regular
up to a time slightly after `d`. These are the events used to define the modifications of `X`. -/



variable [TopologicalSpace ι] {T : Set ι} {R : ι → Set Ω} {d : ι} {ω : Ω}

theorem solution (hR : Antitone R) [hd : (𝓝[>] d).NeBot]
    (hT : ∀ s, d < s → ∃ u ∈ T, d < u ∧ u ≤ s) :
    regularitySetRight T R d = ⋃ d' ∈ T ∩ Set.Ioi d, R d' := by
  ext ω
  simp only [mem_regularitySetRight_iff, Set.mem_inter_iff, Set.mem_iUnion, exists_prop,
    Set.mem_Ioi]
  refine ⟨fun ⟨i, hi, hωi⟩ ↦ ?_, fun ⟨i, hi, hωi⟩ ↦ ⟨i, .inl hi, hωi⟩⟩
  rcases hi with hi | ⟨hi, hdi⟩
  · exact ⟨i, hi, hωi⟩
  · obtain ⟨u, huT, hdu, hu⟩ := hT i (lt_of_le_of_ne hdi fun h ↦ hd.ne (h ▸ hi))
    exact ⟨u, ⟨huT, hdu⟩, hR hu hωi⟩
