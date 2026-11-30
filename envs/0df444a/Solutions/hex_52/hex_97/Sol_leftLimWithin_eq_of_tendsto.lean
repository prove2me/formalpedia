-- Prove2me | solution 1 for leftLimWithin_eq_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:31:09.402283+00:00
-- url     : https://prove2.me/submissions/4b3552bc-f19d-4425-bf46-c3aaa83477d6

import Theorems.hex_10.hex_7d.Thm_nhdsWithin_Ioi_inter_neBot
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

theorem solution [hα : TopologicalSpace α] [h'α : OrderTopology α] [T2Space β]
    {f : α → β} {s : Set α} {a : α} {y : β} [h : (𝓝[Iio a ∩ s] a).NeBot]
    (h' : Tendsto f (𝓝[Iio a ∩ s] a) (𝓝 y)) :
    leftLimWithin f s a = y := by
  have h'' : ∃ y, Tendsto f (𝓝[Iio a ∩ s] a) (𝓝 y) := ⟨y, h'⟩
  rw [h'α.topology_eq_generate_intervals] at h h' h''
  simp only [leftLimWithin, neBot_iff.mp h, h'', not_true, or_self_iff, ite_false]
  exact lim_eq h'
/-! ### Regularisation: the within left/right limit is one-sided continuous within `s`

These mirror the original `continuousWithinAt_leftLim_Iic` etc.: they take only the single-point
hypothesis that `f` admits a within left (resp. right) limit at `a`, and split into cases according
to whether the within-neighbourhood at each nearby point is `⊥`, has no limit, or has a limit. The
conclusions are stated *within* `s` (`Iic a ∩ s` in place of `Iic a`); restricting to `s` is what
lets the degenerate cases go through, so no density hypothesis is needed. -/

/-! ### Behaviour at infinity -/
