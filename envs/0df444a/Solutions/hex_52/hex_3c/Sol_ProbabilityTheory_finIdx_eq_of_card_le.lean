-- Prove2me | solution 1 for ProbabilityTheory.finIdx_eq_of_card_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:27:50.057139+00:00
-- url     : https://prove2.me/submissions/7e5f3694-8cf9-4bd1-8781-34b6e87f01a1

import Definitions.hex_c8.hex_fb.Def_SourceProof_faf84a9af9b324644154996f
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

theorem solution (h : #F ≤ k) : finIdx F t k = t := by
  first
  | exact Prove2MeSourceProof.h_faf84a9af9b324644154996f
  | apply Prove2MeSourceProof.h_faf84a9af9b324644154996f <;> assumption
