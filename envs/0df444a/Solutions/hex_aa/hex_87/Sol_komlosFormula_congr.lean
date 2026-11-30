-- Prove2me | solution 1 for komlosFormula_congr
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:05:37.381144+00:00
-- url     : https://prove2.me/submissions/e0f77852-2934-400e-b087-7eba659e51f6

import Definitions.hex_a5.hex_81.Def_SourceProof_53c0ad052b7a7bd62948a507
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

theorem solution (x : ℕ → ℕ → E) {cw1 : ℕ → ℕ → StdSimplex ℝ ℕ}
  {cw2 : ℕ → ℕ → StdSimplex ℝ ℕ} {k : ℕ} (h : ∀ k' ≤ k, cw1 k' = cw2 k') :
  komlosFormula x cw1 k = komlosFormula x cw2 k := by
  first
  | exact Prove2MeSourceProof.h_53c0ad052b7a7bd62948a507
  | apply Prove2MeSourceProof.h_53c0ad052b7a7bd62948a507 <;> assumption
