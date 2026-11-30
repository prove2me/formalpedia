-- Prove2me | solution 1 for Monotone.tendsto_leftLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:24:58.760386+00:00
-- url     : https://prove2.me/submissions/0b0ef94f-aaad-422f-87ab-1c630d84a73f

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto


/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

open Set Filter

open Topology

section

variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

end

open Function

open Monotone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf

variable [TopologicalSpace α] [OrderTopology α]
theorem solution (x : α) :
    Tendsto f (𝓝[Iio x ∩ s] x) (𝓝 (leftLimWithin f s x)) :=
  tendsto_leftLimWithin_of_tendsto
    ⟨_, (hf.tendsto_nhdsLT x).mono_left (nhdsWithin_mono x inter_subset_left)⟩
