-- Prove2me | solution 1 for rightLimWithin_eq_of_nhdsGT_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:11:57.627121+00:00
-- url     : https://prove2.me/submissions/fa9194a3-ca0e-4c5c-b907-255def36a9e3

import Definitions.hex_f1.hex_e3.Def_SourceProof_c390c182185404ff09c2b967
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
    (s : Set α) {a : α} (h : 𝓝[>] a = ⊥) : rightLimWithin f s a = f a := by
  first
  | exact Prove2MeSourceProof.h_c390c182185404ff09c2b967
  | apply Prove2MeSourceProof.h_c390c182185404ff09c2b967 <;> assumption
