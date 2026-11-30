-- Prove2me | solution 1 for rightLimWithin_eq_of_isTop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:31:12.435645+00:00
-- url     : https://prove2.me/submissions/dc4f5404-88ec-4168-ab9c-bbd0f6f0dd2d

import Theorems.hex_0b.hex_5d.Thm_leftLimWithin_eq_of_isBot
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

theorem solution {f : α → β} {s : Set α} {a : α} (ha : IsTop a) :
    rightLimWithin f s a = f a :=
  leftLimWithin_eq_of_isBot (α := αᵒᵈ) ha
/-! ### Regularisation: the within left/right limit is one-sided continuous within `s`

These mirror the original `continuousWithinAt_leftLim_Iic` etc.: they take only the single-point
hypothesis that `f` admits a within left (resp. right) limit at `a`, and split into cases according
to whether the within-neighbourhood at each nearby point is `⊥`, has no limit, or has a limit. The
conclusions are stated *within* `s` (`Iic a ∩ s` in place of `Iic a`); restricting to `s` is what
lets the degenerate cases go through, so no density hypothesis is needed. -/

/-! ### Behaviour at infinity -/
