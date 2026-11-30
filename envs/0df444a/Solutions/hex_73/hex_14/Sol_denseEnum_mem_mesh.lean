-- Prove2me | solution 1 for denseEnum_mem_mesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:21:44.13964+00:00
-- url     : https://prove2.me/submissions/e9993faf-8cd1-482e-bff5-d4ce423371a5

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
  simp only [mesh, Finset.mem_insert, Finset.mem_image]
  exact .inr <| .inr ⟨k, Finset.mem_range.2 hkn, rfl⟩
