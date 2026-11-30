-- Prove2me | solution 1 for bot_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:21:28.775139+00:00
-- url     : https://prove2.me/submissions/4169d53d-5d80-481a-8ef8-29722deb9afc

import Definitions.hex_c5.hex_c4.Def_SourceProof_7e55aba269f0141c23dafa5a
import Definitions.hex_65.hex_9f.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F004

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

theorem solution (ι : Type*) [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] (n : ℕ) : (⊥ : mesh ι n) =
    (⊥ : ι) := by
  first
  | exact Prove2MeSourceProof.h_7e55aba269f0141c23dafa5a
  | apply Prove2MeSourceProof.h_7e55aba269f0141c23dafa5a <;> assumption
