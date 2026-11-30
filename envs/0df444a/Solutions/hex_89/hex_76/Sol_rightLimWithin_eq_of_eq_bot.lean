-- Prove2me | solution 1 for rightLimWithin_eq_of_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:11:57.678313+00:00
-- url     : https://prove2.me/submissions/a0494896-9993-423c-8f65-fed43e3c984d

import Definitions.hex_cf.hex_69.Def_SourceProof_02b9475f384825593d8cc7f1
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

theorem solution [TopologicalSpace α] [OrderTopology α] (f : α → β)
    {s : Set α} {a : α} (h : 𝓝[Ioi a ∩ s] a = ⊥) : rightLimWithin f s a = f a := by
  first
  | exact Prove2MeSourceProof.h_02b9475f384825593d8cc7f1
  | apply Prove2MeSourceProof.h_02b9475f384825593d8cc7f1 <;> assumption
