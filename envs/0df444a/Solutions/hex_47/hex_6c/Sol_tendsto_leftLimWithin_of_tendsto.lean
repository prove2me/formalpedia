-- Prove2me | solution 1 for tendsto_leftLimWithin_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:16:06.196821+00:00
-- url     : https://prove2.me/submissions/bce391e5-82ec-49d8-a4c2-a377bfe56905

import Definitions.hex_5c.hex_e5.Def_SourceProof_76fb4cdab96bc7c4cd1cd176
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

theorem solution [TopologicalSpace α] [h'α : OrderTopology α]
    {f : α → β} {s : Set α} {a : α} (h : ∃ y, Tendsto f (𝓝[Iio a ∩ s] a) (𝓝 y)) :
    Tendsto f (𝓝[Iio a ∩ s] a) (𝓝 (leftLimWithin f s a)) := by
  first
  | exact Prove2MeSourceProof.h_76fb4cdab96bc7c4cd1cd176
  | apply Prove2MeSourceProof.h_76fb4cdab96bc7c4cd1cd176 <;> assumption
