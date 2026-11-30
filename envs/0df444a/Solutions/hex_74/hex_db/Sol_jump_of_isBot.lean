-- Prove2me | solution 1 for jump_of_isBot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:12:32.222133+00:00
-- url     : https://prove2.me/submissions/25e627cb-dcff-4ef2-906f-aaed75c9cd4d

import Theorems.hex_26.hex_34.Thm_jump_congr
import Definitions.hex_52.hex_d7.Def_BrownianMotion_StochasticIntegral_Jump_F000

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/


open Filter

open scoped Topology

variable {T E : Type*} [ConditionallyCompleteLinearOrder T] {f : T → E} {t : T}

open Function

variable [TopologicalSpace T] [OrderTopology T] [AddGroup E] [TopologicalSpace E]

theorem solution (h : IsBot t) :
    Δ f t = 0 := by
  unfold jump
  have : ¬∃ s, s ⋖ t := by
    rintro ⟨s, hs1, hs2⟩
    specialize h s
    grind
  rw [dif_neg this, leftLim_eq_of_eq_bot, sub_self]
  exact nhdsLT_eq_bot_iff.mpr (Or.inl h)
