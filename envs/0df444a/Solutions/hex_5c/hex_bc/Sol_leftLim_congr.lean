-- Prove2me | solution 1 for leftLim_congr
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:11:03.948735+00:00
-- url     : https://prove2.me/submissions/6d25c199-fa2e-472d-a85a-c19884308931

import Theorems.hex_c9.hex_80.Thm_leftLim_congr_u0027__p2m_911044c97ae3
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Order.LeftRightLim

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

theorem solution {E : Type*} [TopologicalSpace E] [T2Space E] {f g : T → E}
    (h : ∀ s ≤ t, f s = g s) :
    Function.leftLim f t = Function.leftLim g t := by
  by_cases h_bot : 𝓝[<] t = ⊥
  · rw [leftLim_eq_of_eq_bot _ h_bot, leftLim_eq_of_eq_bot _ h_bot]
    exact h t le_rfl
  refine leftLim_congr_u0027__p2m_911044c97ae3 h_bot ?_ (h t le_rfl)
  exact eventually_nhdsWithin_of_forall fun s hs ↦ h s (by simp at hs; exact hs.le)
