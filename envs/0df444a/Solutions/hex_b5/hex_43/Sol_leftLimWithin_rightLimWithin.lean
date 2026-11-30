-- Prove2me | solution 1 for leftLimWithin_rightLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:58:14.599937+00:00
-- url     : https://prove2.me/submissions/66589844-3df5-4e27-aea0-78724279c64a

import Theorems.hex_52.hex_97.Thm_leftLimWithin_eq_of_tendsto
import Theorems.hex_4f.hex_b7.Thm_nhdsWithin_inf_principal
import Theorems.hex_89.hex_76.Thm_rightLimWithin_eq_of_eq_bot
import Theorems.hex_89.hex_bf.Thm_rightLimWithin_eq_of_not_tendsto
import Theorems.hex_6f.hex_42.Thm_rightLimWithin_rightLimWithin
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

/-! ### Regularisation: the within left/right limit is one-sided continuous within `s`

These mirror the original `continuousWithinAt_leftLim_Iic` etc.: they take only the single-point
hypothesis that `f` admits a within left (resp. right) limit at `a`, and split into cases according
to whether the within-neighbourhood at each nearby point is `⊥`, has no limit, or has a limit. The
conclusions are stated *within* `s` (`Iic a ∩ s` in place of `Iic a`); restricting to `s` is what
lets the degenerate cases go through, so no density hypothesis is needed. -/

theorem solution [TopologicalSpace α] [OrderTopology α] [T3Space β]
    {f : α → β} {s : Set α} {a : α} [h' : (𝓝[Iio a ∩ s] a).NeBot]
    (h : Tendsto f (𝓝[Iio a ∩ s] a) (𝓝 (leftLimWithin f s a))) :
    leftLimWithin (rightLimWithin f s) s a = leftLimWithin f s a := by
  apply leftLimWithin_eq_of_tendsto
  apply (closed_nhds_basis (leftLimWithin f s a)).tendsto_right_iff.2
  rintro V ⟨V_mem, V_closed⟩
  obtain ⟨b, hb⟩ : (Iio a).Nonempty :=
    (Filter.nonempty_of_mem (show Iio a ∩ s ∈ 𝓝[Iio a ∩ s] a from self_mem_nhdsWithin)).mono
      inter_subset_left
  have hev : ∀ᶠ x in 𝓝[<] a ⊓ 𝓟 s, f x ∈ V := by
    rw [nhdsWithin_inf_principal]; exact h.eventually V_mem
  obtain ⟨u, hua, hu⟩ := (nhdsLT_basis_of_exists_lt ⟨b, hb⟩).eventually_iff.1
    (Filter.eventually_inf_principal.1 hev)
  filter_upwards [nhdsWithin_mono a inter_subset_left (Ioo_mem_nhdsLT hua), self_mem_nhdsWithin]
    with c hc hcs
  rcases eq_or_neBot (𝓝[Ioi c ∩ s] c) with h'c | h'c
  · simpa [h'c, rightLimWithin_eq_of_eq_bot] using hu hc hcs.2
  by_cases! h''c : ¬ ∃ y, Tendsto f (𝓝[Ioi c ∩ s] c) (𝓝 y)
  · simpa [rightLimWithin_eq_of_not_tendsto _ h''c] using hu hc hcs.2
  apply V_closed.mem_of_tendsto (tendsto_rightLimWithin_of_tendsto h''c)
  rw [← nhdsWithin_inf_principal]
  refine Filter.eventually_inf_principal.2 ?_
  filter_upwards [Ioo_mem_nhdsGT hc.2] with d hd hds
  exact hu ⟨hc.1.trans hd.1, hd.2⟩ hds
/-! ### Behaviour at infinity -/
