-- Prove2me | solution 1 for ContinuousWithinAt.leftLimWithin_eq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:38:32.281508+00:00
-- url     : https://prove2.me/submissions/4db802cf-477d-4488-9979-4b6e297b0bd4

import Theorems.hex_b2.hex_a0.Thm_leftLimWithin_eq_of_eq_bot
import Theorems.hex_52.hex_97.Thm_leftLimWithin_eq_of_tendsto
import Theorems.hex_7d.hex_f9.Thm_rightLimWithin_eq_of_isTop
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

theorem solution [TopologicalSpace α] [OrderTopology α] [T2Space β]
    {f : α → β} {s : Set α} {a : α} (hf : ContinuousWithinAt f (Iic a ∩ s) a) :
    leftLimWithin f s a = f a := by
  rcases eq_or_neBot (𝓝[Iio a ∩ s] a) with h' | h'
  · simp [leftLimWithin_eq_of_eq_bot f h']
  apply leftLimWithin_eq_of_tendsto
  exact hf.tendsto.mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ Iio_subset_Iic_self))
