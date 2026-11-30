-- Prove2me | solution 1 for ProbabilityTheory.finIdx_zero_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:35:33.410101+00:00
-- url     : https://prove2.me/submissions/9ba0cb48-30fa-4e75-be3c-c8677e09b0f3

import Definitions.hex_8a.hex_9b.Def_SourceProof_32471847d12d367aec2b1419
import Definitions.hex_da.hex_1b.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F000_BM8fd8dc52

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



variable {F : Finset ι} {t : ι} {k l : ℕ}

theorem solution [OrderBot ι] (hbot : ⊥ ∈ F) : finIdx F t 0 = ⊥ := by
  first
  | exact Prove2MeSourceProof.h_32471847d12d367aec2b1419
  | apply Prove2MeSourceProof.h_32471847d12d367aec2b1419 <;> assumption
