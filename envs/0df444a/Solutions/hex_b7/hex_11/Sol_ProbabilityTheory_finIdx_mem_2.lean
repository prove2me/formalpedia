-- Prove2me | solution 2 for ProbabilityTheory.finIdx_mem
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:46:58.705652+00:00
-- url     : https://prove2.me/submissions/53c192bc-30fd-4a3d-be85-bf093891bcc9

import Definitions.hex_25.hex_ce.Def_SourceProof_42d199daffea487936d64d49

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

theorem solution (h : k < #F) : finIdx F t k ∈ F := by
  first
  | exact Prove2MeSourceProof.h_42d199daffea487936d64d49
  | apply Prove2MeSourceProof.h_42d199daffea487936d64d49 <;> assumption

