-- Prove2me | solution 1 for leftLim_add_jump_of_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:15:33.88222+00:00
-- url     : https://prove2.me/submissions/efd2f8f9-3923-4636-9b2f-d1073054388d

import Theorems.hex_4d.hex_0b.Thm_jump_of_nhdsLT_neBot
import Theorems.hex_69.hex_07.Thm_jump_of_nhdsLT_ne_bot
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

theorem solution {E : Type*} [AddCommGroup E] [TopologicalSpace E] {f : T → E}
    (h : 𝓝[<] t ≠ ⊥) :
    leftLim f t + Δ f t = f t := by
  rw [jump_of_nhdsLT_ne_bot h, add_sub_assoc', add_sub_cancel_left]
