-- Prove2me | solution 1 for mapClusterPt_leftLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:32:08.11968+00:00
-- url     : https://prove2.me/submissions/b04bdcad-f3b0-4598-9bc6-49d278fae225

import Theorems.hex_b2.hex_a0.Thm_leftLimWithin_eq_of_eq_bot
import Theorems.hex_03.hex_03.Thm_leftLimWithin_eq_of_not_tendsto
import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto
import Theorems.hex_7c.hex_db.Thm_tendsto_rightLimWithin_of_tendsto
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
    (f : α → β) {s : Set α} {a : α} (ha : a ∈ s) :
    MapClusterPt (leftLimWithin f s a) (𝓝[Iic a ∩ s] a) f := by
  have A : (𝓝 (f a) ⊓ map f (𝓝[Iic a ∩ s] a)).NeBot := by
    refine inf_neBot_iff.mpr (fun t ht t' ht' ↦ ?_)
    refine ⟨f a, mem_of_mem_nhds ht, ?_⟩
    simp only [mem_map] at ht'
    apply mem_of_mem_nhdsWithin (show a ∈ Iic a ∩ s from ⟨le_refl a, ha⟩) ht'
  rcases eq_or_neBot (𝓝[Iio a ∩ s] a) with h' | h'
  · simp only [MapClusterPt, ClusterPt, h', leftLimWithin_eq_of_eq_bot, A]
  by_cases! H : ¬ ∃ y, Tendsto f (𝓝[Iio a ∩ s] a) (𝓝 y)
  · simp [MapClusterPt, ClusterPt, H, leftLimWithin_eq_of_not_tendsto, A]
  have : MapClusterPt (leftLimWithin f s a) (𝓝[Iio a ∩ s] a) f :=
    (tendsto_leftLimWithin_of_tendsto H).mapClusterPt
  exact MapClusterPt.mono this (nhdsWithin_mono _ (inter_subset_inter_left _ Iio_subset_Iic_self))
/-! ### Regularisation: the within left/right limit is one-sided continuous within `s`

These mirror the original `continuousWithinAt_leftLim_Iic` etc.: they take only the single-point
hypothesis that `f` admits a within left (resp. right) limit at `a`, and split into cases according
to whether the within-neighbourhood at each nearby point is `⊥`, has no limit, or has a limit. The
conclusions are stated *within* `s` (`Iic a ∩ s` in place of `Iic a`); restricting to `s` is what
lets the degenerate cases go through, so no density hypothesis is needed. -/

/-! ### Behaviour at infinity -/
