-- Prove2me | solution 1 for komlos_convex_weights
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:05:48.609195+00:00
-- url     : https://prove2.me/submissions/6d4b648c-3493-4f39-bc6e-4a6b2fee7b6e

import Definitions.hex_5c.hex_08.Def_SourceProof_3a0236751b4629204574edab
import Definitions.hex_5b.hex_c8.Def_BrownianMotion_StochasticIntegral_Komlos_F002

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/


variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module


variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

theorem solution {x : ℕ → ℕ → E} (hx : ∀ i : ℕ, ∃ M : ℝ, ∀ n, ‖x i n‖ ≤ M) :
    ∃ (cw : ℕ → ℕ → StdSimplex ℝ ℕ),
    (∀ k : ℕ, ∃ glim : E, Tendsto (komlosFormula x cw k k) atTop (𝓝 glim))
    ∧ (∀ k n, ∀ m < n, (cw k n).weights m = 0) := by
  first
  | exact Prove2MeSourceProof.h_3a0236751b4629204574edab
  | apply Prove2MeSourceProof.h_3a0236751b4629204574edab <;> assumption
