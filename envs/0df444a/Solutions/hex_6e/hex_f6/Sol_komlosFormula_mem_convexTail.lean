-- Prove2me | solution 1 for komlosFormula_mem_convexTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:05:37.366871+00:00
-- url     : https://prove2.me/submissions/1020ffef-7819-4dea-9b14-01f9eb23cd90

import Definitions.hex_3e.hex_eb.Def_SourceProof_4669e2699f1985b811583f9a
import Definitions.hex_36.hex_cf.Def_BrownianMotion_StochasticIntegral_Komlos_F000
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


theorem solution (x : ℕ → ℕ → E) {cw : ℕ → ℕ → StdSimplex ℝ ℕ}
    (hcw : ∀ k n, ∀ m < n, (cw k n).weights m = 0) {i k : ℕ} (hik : i ≤ k) :
    komlosFormula x cw k i ∈ convexTail (komlosFormula x cw i i) := by
  first
  | exact Prove2MeSourceProof.h_4669e2699f1985b811583f9a
  | apply Prove2MeSourceProof.h_4669e2699f1985b811583f9a <;> assumption
