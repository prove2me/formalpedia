-- Prove2me | solution 1 for tendsto_rightLimWithin_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:16:08.517721+00:00
-- url     : https://prove2.me/submissions/33b362df-733e-4324-a658-1776c2f9505a

import Definitions.hex_05.hex_b3.Def_SourceProof_6a389c421bbacb8d26ef33f8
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

theorem solution [TopologicalSpace α] [OrderTopology α]
    {f : α → β} {s : Set α} {a : α} (h : ∃ y, Tendsto f (𝓝[Ioi a ∩ s] a) (𝓝 y)) :
    Tendsto f (𝓝[Ioi a ∩ s] a) (𝓝 (rightLimWithin f s a)) := by
  first
  | exact Prove2MeSourceProof.h_6a389c421bbacb8d26ef33f8
  | apply Prove2MeSourceProof.h_6a389c421bbacb8d26ef33f8 <;> assumption
