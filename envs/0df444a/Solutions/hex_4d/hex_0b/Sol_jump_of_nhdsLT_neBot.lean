-- Prove2me | solution 1 for jump_of_nhdsLT_neBot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:14:42.643618+00:00
-- url     : https://prove2.me/submissions/81d56411-d509-4d1e-a4cf-62fdc38a8ce8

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

theorem solution [h : (𝓝[<] t).NeBot] :
    Δ f t = f t - Function.leftLim f t := by
  rw [jump_of_nhdsLT_ne_bot h.ne]
