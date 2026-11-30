-- Prove2me | solution 1 for continuousWithinAt_rightLimWithin_Ici_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:55:32.862741+00:00
-- url     : https://prove2.me/submissions/2b631092-e86c-4493-aba2-4601d903ace5

import Definitions.hex_21.hex_97.Def_SourceProof_3b5ac20ccfde2f19136cd72d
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


theorem solution [TopologicalSpace α] [OrderTopology α]
    [T3Space β] {f : α → β} {s : Set α} {a : α} (hs : Dense s)
    (hs' : ∀ᶠ c in 𝓝[>] a, 𝓝[>] c = ⊥ → c ∈ s)
    (h : Tendsto f (𝓝[Ioi a ∩ s] a) (𝓝 (rightLimWithin f s a)))
    (hlim : ∀ᶠ c in 𝓝[>] a, Tendsto f (𝓝[Ioi c ∩ s] c) (𝓝 (rightLimWithin f s c))) :
    ContinuousWithinAt (rightLimWithin f s) (Ici a) a := by
  first
  | exact Prove2MeSourceProof.h_3b5ac20ccfde2f19136cd72d
  | apply Prove2MeSourceProof.h_3b5ac20ccfde2f19136cd72d <;> assumption
