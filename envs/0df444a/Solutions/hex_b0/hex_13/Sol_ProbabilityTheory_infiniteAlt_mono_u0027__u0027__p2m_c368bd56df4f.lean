-- Prove2me | solution 1 for ProbabilityTheory.infiniteAlt_mono_u0027__u0027__p2m_c368bd56df4f
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:38:12.986355+00:00
-- url     : https://prove2.me/submissions/c2a0030e-8b63-45af-bf50-0a6f46b5e9f1

import Definitions.hex_9e.hex_86.Def_SourceProof_c368bd56df4fe4e8a9b71c58
import Definitions.hex_ab.hex_22.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F004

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

theorem solution {T : Set ι} {s t : ι} (h : s ≤ t) :
    infiniteAlt T s X a b ⊆ infiniteAlt T t X a b := by
  first
  | exact Prove2MeSourceProof.h_c368bd56df4fe4e8a9b71c58
  | apply Prove2MeSourceProof.h_c368bd56df4fe4e8a9b71c58 <;> assumption
