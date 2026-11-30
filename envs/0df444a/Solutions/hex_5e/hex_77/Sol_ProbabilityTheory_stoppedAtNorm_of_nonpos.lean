-- Prove2me | solution 1 for ProbabilityTheory.stoppedAtNorm_of_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:36:34.675125+00:00
-- url     : https://prove2.me/submissions/c8da6a5d-31fb-4e13-879b-739cc955d116

import Definitions.hex_f7.hex_07.Def_BrownianMotion_StochasticIntegral_LocalizingLeastGE_F001

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Yongxi Lin
-/


open MeasureTheory Function
open scoped Topology

open ProbabilityTheory

variable {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem solution {ι : Type*} [ConditionallyCompleteLinearOrderBot ι]
    (X : ι → Ω → E) {r : ℝ} (hr : r ≤ 0) :
    stoppedAtNorm X r = fun _ _ ↦ 0 := by
  unfold stoppedAtNorm
  ext t ω
  suffices leastGE (fun i ω ↦ ‖X i ω‖) r ω = ⊥ by simp [stoppedProcess, this]
  unfold leastGE hittingAfter
  simp only [bot_le, Set.mem_Ici, true_and]
  have h_le : r ≤ ‖X ⊥ ω‖ := by grw [hr]; positivity
  rw [if_pos ⟨⊥, le_rfl, by simpa⟩]
  simp only [WithTop.coe_eq_bot]
  refine le_antisymm ?_ bot_le
  rw [csInf_le_iff (by simp) ⟨⊥, by simpa⟩]
  refine fun i hi ↦ ?_
  simp only [mem_lowerBounds, Set.mem_ofPred_eq] at hi
  exact hi ⊥ h_le
