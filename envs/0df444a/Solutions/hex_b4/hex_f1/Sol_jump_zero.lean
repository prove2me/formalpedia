-- Prove2me | solution 1 for jump_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:30:51.48297+00:00
-- url     : https://prove2.me/submissions/ea2f7b93-107d-46ba-8457-4c0edf685265

import Theorems.hex_dd.hex_66.Thm_leftLim_add_jump_of_not_covBy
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

theorem solution [T2Space E] : Δ (fun _ : T ↦ (0 : E)) t = 0 := by
  unfold jump
  split_ifs with h
  · simp
  · simp only [zero_sub, neg_eq_zero]
    by_cases h_bot : IsBot t
    · rw [leftLim_eq_of_eq_bot]
      rw [nhdsLT_eq_bot_iff]
      exact Or.inl h_bot
    · have : (𝓝[<] t).NeBot := by
        constructor
        rw [ne_eq, nhdsLT_eq_bot_iff]
        simp [h_bot, h]
      rw [leftLim_eq_of_tendsto]
      exact tendsto_const_nhds
