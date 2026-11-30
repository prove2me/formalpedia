-- Prove2me | solution 1 for jump_of_covBy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:21:46.622466+00:00
-- url     : https://prove2.me/submissions/a570effb-b458-467b-9f10-0f33e6118302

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

theorem solution [AddGroup E] [TopologicalSpace E] {s : T} (h : s ⋖ t) : Δ f t = f t - f s := by
  have h_exists : ∃ s, s ⋖ t := ⟨s, h⟩
  rw [jump, dif_pos h_exists]
  congr
  exact CovBy.unique_left h_exists.choose_spec h
