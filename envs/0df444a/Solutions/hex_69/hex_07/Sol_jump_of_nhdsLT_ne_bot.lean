-- Prove2me | solution 1 for jump_of_nhdsLT_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:13:59.053581+00:00
-- url     : https://prove2.me/submissions/75617fce-99e4-43d3-9d24-8b326668efe1

import Theorems.hex_5d.hex_8b.Thm_jump_bot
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

theorem solution (h : 𝓝[<] t ≠ ⊥) :
    Δ f t = f t - Function.leftLim f t := by
  simp only [ne_eq, nhdsLT_eq_bot_iff, not_or, not_exists] at h
  simp [jump, h]
