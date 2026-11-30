-- Prove2me | solution 1 for leftLimWithin_eq_of_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:05:56.787445+00:00
-- url     : https://prove2.me/submissions/c63b4140-795a-426c-9c6d-49938f754ece

import Definitions.hex_cf.hex_62.Def_SourceProof_18c47b358b896fbe58305413
import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Left and right limits within a set
-/


open Set Filter

open Topology



variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

/-! ### The within-neighbourhood filter is `NeBot` under a density hypothesis -/

/-! ### Basic characterisations of the within left/right limit -/

theorem solution [hα : TopologicalSpace α] [h'α : OrderTopology α] (f : α → β)
    {s : Set α} {a : α} (h : 𝓝[Iio a ∩ s] a = ⊥) : leftLimWithin f s a = f a := by
  first
  | exact Prove2MeSourceProof.h_18c47b358b896fbe58305413
  | apply Prove2MeSourceProof.h_18c47b358b896fbe58305413 <;> assumption
