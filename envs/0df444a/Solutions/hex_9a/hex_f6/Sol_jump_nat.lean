-- Prove2me | solution 1 for jump_nat
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:16:19.143988+00:00
-- url     : https://prove2.me/submissions/a3dc995e-0c86-4943-82b8-67d5a8c7f642

import Theorems.hex_5d.hex_8b.Thm_jump_bot
import Theorems.hex_b8.hex_80.Thm_jump_of_covBy
import Theorems.hex_b3.hex_b3.Thm_leftLim_add_jump_of_ne_bot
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

theorem solution {f : ℕ → E} (n : ℕ) : Δ f n = f n - f (n - 1) := by
  cases n with
  | zero => rw [← Nat.bot_eq_zero, jump_bot]; simp
  | succ n => have : (n : ℕ) ⋖ n + 1 := ⟨by simp, by grind⟩; simp [jump_of_covBy this]
