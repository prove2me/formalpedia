-- Prove2me | solution 1 for denseSet_countable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:21:42.642326+00:00
-- url     : https://prove2.me/submissions/742ab69b-8737-4f6c-a833-7ac81ae8c589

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
    (denseSet ι).Countable :=
  (((TopologicalSpace.exists_countable_dense ι).choose_spec.1.union (by simp)).union
    countable_setOfPred_isolated_right).union countable_setOfPred_isolated_left
