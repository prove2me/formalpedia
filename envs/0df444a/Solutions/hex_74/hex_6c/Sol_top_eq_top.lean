-- Prove2me | solution 1 for top_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:48:18.137394+00:00
-- url     : https://prove2.me/submissions/524685d9-473e-481c-9945-280775fa9f7c

import Definitions.hex_3f.hex_16.Def_SourceProof_c03ae4b1686f623a21166e08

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

@[simp]
theorem solution (ι : Type*) [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] (n : ℕ) : (⊤ : mesh ι n) =
    (⊤ : ι) := by
  first
  | exact Prove2MeSourceProof.h_c03ae4b1686f623a21166e08
  | apply Prove2MeSourceProof.h_c03ae4b1686f623a21166e08 <;> assumption

