-- Prove2me | solution 2 for ProbabilityTheory.altSet_eq_upcrossingsBefore
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:47:11.437226+00:00
-- url     : https://prove2.me/submissions/e2d3c0c0-fdba-4e2a-90c9-d33a390fe6dc

import Definitions.hex_cb.hex_7d.Def_SourceProof_fdb2730372588e1829c5d0cd

import Definitions.hex_da.hex_1b.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F000_BM8fd8dc52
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



variable {a b : ℝ} {t : ι} {F : Finset ι} {m : ℕ}

theorem solution (hab : a < b) :
    altSet X F a b m = {ω | m ≤ upcrossingsBefore a b (fun k ↦ X (finIdx F t k)) #F ω} := by
  first
  | exact Prove2MeSourceProof.h_fdb2730372588e1829c5d0cd
  | apply Prove2MeSourceProof.h_fdb2730372588e1829c5d0cd <;> assumption

