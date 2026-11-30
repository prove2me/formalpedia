-- Prove2me | solution 1 for ProbabilityTheory.measure_infiniteAlt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:46:26.463863+00:00
-- url     : https://prove2.me/submissions/9a9b10f1-4126-4223-8479-af7f084d6dec

import Definitions.hex_4d.hex_f2.Def_SourceProof_9765564f0602037e0ef9b77b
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

section UpcrossingBound

variable {a b : ℝ} {t : ι} {F : Finset ι} {m : ℕ}

end UpcrossingBound

/-! ### Selection of alternating tuples from frequent oscillation -/

section Selection

variable [TopologicalSpace ι] [OrderTopology ι]

variable {T : Set ι} {x d : ι} {a b : ℝ} {ω : Ω}

end Selection

/-! ### Maximal inequality along finite time sets -/

section Maximal

variable {t : ι} {F : Finset ι} {lam : ℝ}

-- todo name

end Maximal

/-! ## Maximal inequality for countable sets -/



variable {T : Set ι} {t : ι} {a b lam : ℝ} {m : ℕ}

variable [OrderBot ι]


theorem solution [IsFiniteMeasure μ]
    (hX : IsRealQuasimartingale 𝓕 X μ) (hab : a < b) (hT : T.Countable) :
    μ (infiniteAlt T t X a b) = 0 := by
  first
  | exact Prove2MeSourceProof.h_9765564f0602037e0ef9b77b
  | apply Prove2MeSourceProof.h_9765564f0602037e0ef9b77b <;> assumption
