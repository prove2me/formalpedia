-- Prove2me | solution 2 for denseEnum_mem_mesh
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:38:37.627236+00:00
-- url     : https://prove2.me/submissions/df9bf451-18ae-4c02-9c64-d71c27b0e98d

import Definitions.hex_0c.hex_c9.Def_SourceProof_415f66805cfc5886b1506eb7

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
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {k n : ℕ} (hkn : k < n) :
    denseEnum ι k ∈ mesh ι n := by
  first
  | exact Prove2MeSourceProof.h_415f66805cfc5886b1506eb7
  | apply Prove2MeSourceProof.h_415f66805cfc5886b1506eb7 <;> assumption

