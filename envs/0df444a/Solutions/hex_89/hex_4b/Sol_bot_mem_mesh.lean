-- Prove2me | solution 1 for bot_mem_mesh
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:38:38.470065+00:00
-- url     : https://prove2.me/submissions/594b3984-1fc6-4b40-8168-c8306ff449e3

import Definitions.hex_13.hex_bb.Def_SourceProof_addc04b7a97bc9cc727b371a

import Definitions.hex_6e.hex_c6.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F003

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
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] (n : ℕ) :
    (⊥ : ι) ∈ mesh ι n := by
  first
  | exact Prove2MeSourceProof.h_addc04b7a97bc9cc727b371a
  | apply Prove2MeSourceProof.h_addc04b7a97bc9cc727b371a <;> assumption

