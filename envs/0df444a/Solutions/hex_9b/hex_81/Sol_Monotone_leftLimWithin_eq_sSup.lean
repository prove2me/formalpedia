-- Prove2me | solution 1 for Monotone.leftLimWithin_eq_sSup
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:47:51.051471+00:00
-- url     : https://prove2.me/submissions/85366108-cec6-401f-811d-aaa3d02aaf6a

import Theorems.hex_52.hex_97.Thm_leftLimWithin_eq_of_tendsto
import Theorems.hex_d3.hex_d2.Thm_tendsto_leftLimWithin_atBot_of_tendsto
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
    [(𝓝[Iio x ∩ s] x).NeBot] : leftLimWithin f s x = sSup (f '' Iio x) :=
  leftLimWithin_eq_of_tendsto
    ((hf.tendsto_nhdsLT x).mono_left (nhdsWithin_mono x inter_subset_left))
