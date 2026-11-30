-- Prove2me | solution 1 for komlos_uniform_convergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:21:36.080891+00:00
-- url     : https://prove2.me/submissions/0d3d26d3-ef7c-4a76-957d-042b81957de2

import Definitions.hex_99.hex_33.Def_SourceProof_7035be1c74a5e1f6cd818437
import Definitions.hex_9c.hex_c0.Def_BrownianMotion_StochasticIntegral_Komlos_F001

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

omit [CompleteSpace E] in

theorem solution (x : ℕ → ℕ → E) {cw : ℕ → ℕ → StdSimplex ℝ ℕ}
    (hcw : ∀ k n, ∀ m < n, (cw k n).weights m = 0) {i : ℕ} {lim : E}
    (hlim : Tendsto (komlosFormula x cw i i) atTop (𝓝 lim)) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k ≥ i, dist (komlosFormula x cw k i n) lim < ε := by
  first
  | exact Prove2MeSourceProof.h_7035be1c74a5e1f6cd818437
  | apply Prove2MeSourceProof.h_7035be1c74a5e1f6cd818437 <;> assumption
