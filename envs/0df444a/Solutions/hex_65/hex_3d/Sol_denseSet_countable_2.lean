-- Prove2me | solution 2 for denseSet_countable
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:38:36.083328+00:00
-- url     : https://prove2.me/submissions/f2f8136e-95f6-4afc-85f3-8c649316f52e

import Definitions.hex_fd.hex_96.Def_SourceProof_ce83270758d20e42d9cf0ee2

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

theorem solution (ι : Type*) [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] :
    (denseSet ι).Countable := by
  first
  | exact Prove2MeSourceProof.h_ce83270758d20e42d9cf0ee2
  | apply Prove2MeSourceProof.h_ce83270758d20e42d9cf0ee2 <;> assumption

