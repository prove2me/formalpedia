-- Prove2me | solution 1 for exists_mem_denseSet_Ico
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:01:10.168478+00:00
-- url     : https://prove2.me/submissions/aad97d64-21a2-416d-ad5a-4fcdee2100cf

import Definitions.hex_b5.hex_19.Def_SourceProof_b70cb379f2154f6c90ab24c2
import Definitions.hex_20.hex_a2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F001

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology


theorem solution {ι : Type*} [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {a b : ι} (hab : a < b) :
    ∃ d ∈ denseSet ι, a ≤ d ∧ d < b := by
  first
  | exact Prove2MeSourceProof.h_b70cb379f2154f6c90ab24c2
  | apply Prove2MeSourceProof.h_b70cb379f2154f6c90ab24c2 <;> assumption
