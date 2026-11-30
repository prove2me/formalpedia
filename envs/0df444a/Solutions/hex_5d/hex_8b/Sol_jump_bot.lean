-- Prove2me | solution 1 for jump_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:13:15.664561+00:00
-- url     : https://prove2.me/submissions/8e70360b-269a-4b18-8a93-99b2579a9102

import Theorems.hex_74.hex_db.Thm_jump_of_isBot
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

theorem solution {T : Type*} [ConditionallyCompleteLinearOrderBot T] [TopologicalSpace T]
    [OrderTopology T] {f : T → E} :
    Δ f ⊥ = 0 := by simp
