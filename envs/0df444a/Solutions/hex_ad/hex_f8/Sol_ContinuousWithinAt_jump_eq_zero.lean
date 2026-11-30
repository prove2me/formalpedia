-- Prove2me | solution 1 for ContinuousWithinAt.jump_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:25:32.712645+00:00
-- url     : https://prove2.me/submissions/5e7c6806-4bf7-4495-9835-16e210c84842

import Theorems.hex_0e.hex_7f.Thm_jump_eq_zero_of_tendsto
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

theorem solution [T2Space E]
    (h' : 𝓝[<] t ≠ ⊥) (h : ContinuousWithinAt f (Set.Iic t) t) :
    Δ f t = 0 := by
  apply jump_eq_zero_of_tendsto h'
  exact h.tendsto.mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
