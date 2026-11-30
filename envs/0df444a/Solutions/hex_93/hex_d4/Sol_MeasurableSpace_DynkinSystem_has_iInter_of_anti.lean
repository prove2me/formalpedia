-- Prove2me | solution 1 for MeasurableSpace.DynkinSystem.has_iInter_of_anti
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:26:49.131126+00:00
-- url     : https://prove2.me/submissions/a1da1d5c-292a-4b49-9cf9-f3e66686efc2

import Theorems.hex_c1.hex_00.Thm_MeasurableSpace_DynkinSystem_has_iUnion_of_mono
import Definitions.hex_ff.hex_f8.Def_BrownianMotion_Auxiliary_SetAlgebra_F000

/-
Copyright (c) 2024 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/


open MeasurableSpace Set

open MeasureTheory

variable {α : Type*}

/-
This file is ready to be upstreamed to Mathlilb almost as it is, just move the PiSystem section to
the Mathlib.MeasureTheory.PiSystem file, the rest can be put at the end of
Mathlib.MeasureTheory.SetAlgebra as it is.
Remember to update the docstrings of the Mathlib files accordingly.
-/

open MeasureTheory.MonotoneClass

variable (C : MonotoneClass α)



-- TODO: put this in Mathlib.MeasureTheory.PiSystem perhaps, just after
-- `MeasurableSpace.DynkinSystem.has_diff`

variable {α : Type*} (d : DynkinSystem α)

theorem solution {α : Type*} (d : DynkinSystem α)
    {B : ℕ → Set α} (h_anti : Antitone B) (hB : ∀ (i : ℕ), d.Has (B i)) : d.Has (⋂ i, B i) := by
  have h_sdiff : d.Has (⋃ n, (B n) \ (B (n + 1))) := by
    refine d.has_iUnion (fun i j hij  ↦ ?_) (fun n ↦ d.has_sdiff (hB n) (hB _) (h_anti n.le_succ))
    cases lt_or_gt_of_ne hij <;> simp only [disjoint_left, mem_sdiff, not_and, not_not, and_imp]
    · exact fun x hx₁ hx₂ hx₃ ↦ (hx₂ <| h_anti (by grind) hx₃).elim
    · exact fun _ h _ _ ↦ h_anti (by grind) h
  have : ⋂ n, B n = (( ⋃ n, (B n) \ (B (n + 1)) ) ∪ ( B 0 )ᶜ)ᶜ := by
    ext x
    refine ⟨by simp_all, ?_⟩
    simp only [compl_union, compl_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_sdiff,
      not_and, not_not, and_imp]
    exact fun h h0 i ↦ Nat.recOn i h0 fun n ih ↦ h n ih
  rw [this, ← d.has_compl_iff, compl_compl]
  exact d.has_union h_sdiff (d.has_compl (hB 0)) (disjoint_left.mpr
    fun x hx₁ hx₂ ↦ hx₂ (h_anti (Nat.zero_le _) (mem_iUnion.mp hx₁).choose_spec.1))
