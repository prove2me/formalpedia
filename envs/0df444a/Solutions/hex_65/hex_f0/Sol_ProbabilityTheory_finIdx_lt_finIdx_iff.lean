-- Prove2me | solution 1 for ProbabilityTheory.finIdx_lt_finIdx_iff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:27:49.957826+00:00
-- url     : https://prove2.me/submissions/aea795e5-b54b-4a02-96b2-d8ebef12fc1c

import Definitions.hex_8a.hex_20.Def_SourceProof_d5d96a66ec33cee4f5fb2514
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

theorem solution (hk : k < #F) (hl : l < #F) :
    finIdx F t k < finIdx F t l ↔ k < l := by
  first
  | exact Prove2MeSourceProof.h_d5d96a66ec33cee4f5fb2514
  | apply Prove2MeSourceProof.h_d5d96a66ec33cee4f5fb2514 <;> assumption
