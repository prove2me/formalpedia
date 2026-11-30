-- Prove2me | solution 1 for komlosFormula_succ
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:05:37.158364+00:00
-- url     : https://prove2.me/submissions/5f88d6f0-57cb-431a-a7ca-42a06860901f

import Definitions.hex_4c.hex_47.Def_SourceProof_7b931b942013dd35fd86fb89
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

theorem solution (x : ℕ → ℕ → E) (cw : ℕ → ℕ → StdSimplex ℝ ℕ) (k i n : ℕ) :
    komlosFormula x cw (k + 1) i n =
      (cw (k + 1) n).weights.sum fun j c ↦ c • komlosFormula x cw k i j := by
  first
  | exact Prove2MeSourceProof.h_7b931b942013dd35fd86fb89
  | apply Prove2MeSourceProof.h_7b931b942013dd35fd86fb89 <;> assumption
