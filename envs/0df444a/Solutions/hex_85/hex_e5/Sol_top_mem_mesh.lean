-- Prove2me | solution 1 for top_mem_mesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:16:14.88668+00:00
-- url     : https://prove2.me/submissions/083a241a-3d9a-4609-bd59-5e9dc286c549

import Definitions.hex_14.hex_54.Def_SourceProof_4fdfea6d6d696ad31933a4d9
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
    (⊤ : ι) ∈ mesh ι n := by
  first
  | exact Prove2MeSourceProof.h_4fdfea6d6d696ad31933a4d9
  | apply Prove2MeSourceProof.h_4fdfea6d6d696ad31933a4d9 <;> assumption
