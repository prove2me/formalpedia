-- Prove2me | solution 1 for Monotone.rightLimWithin_eq_sInf
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:57:43.257551+00:00
-- url     : https://prove2.me/submissions/b589e0a9-564e-42ee-91a4-b312a7b1f6b2

import Theorems.hex_9b.hex_81.Thm_Monotone_leftLimWithin_eq_sSup
import Theorems.hex_9e.hex_e3.Thm_rightLimWithin_eq_of_tendsto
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

section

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

/-! ### Behaviour at infinity -/

end

open Function

open Monotone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf

theorem solution [TopologicalSpace α] [OrderTopology α]
    [(𝓝[Ioi x ∩ s] x).NeBot] : rightLimWithin f s x = sInf (f '' Ioi x) :=
  rightLimWithin_eq_of_tendsto
    ((hf.tendsto_nhdsGT x).mono_left (nhdsWithin_mono x inter_subset_left))
