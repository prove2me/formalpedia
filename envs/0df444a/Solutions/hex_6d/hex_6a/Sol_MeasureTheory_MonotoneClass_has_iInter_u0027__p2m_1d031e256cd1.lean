-- Prove2me | solution 1 for MeasureTheory.MonotoneClass.has_iInter_u0027__p2m_1d031e256cd1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:27:05.502164+00:00
-- url     : https://prove2.me/submissions/1c86e4bf-f837-4798-8ae9-b224b7b000d6

import Theorems.hex_88.hex_d0.Thm_MeasureTheory_MonotoneClass_has_iUnion_u0027__p2m_6449bdb3b398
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

theorem solution {β} [Nonempty β] [Countable β] [LinearOrder β]
    {A : β → Set α} (hC : ∀ i, C.Has (A i)) (h_mono : Antitone A) :
    C.Has (⋂ i, A i) := by
  have ⟨f, hf⟩ := exists_surjective_nat β
  have ⟨B, hB_mono, hB⟩ : ∃ i : ℕ → β, Monotone i ∧ ∀ b : β, ∃ n, b ≤ i n := by
    refine ⟨fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one f,
      fun n m hnm ↦ Finset.sup'_le _ _ fun i hi ↦ Finset.le_sup' f (by grind), fun b ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hf b
    exact ⟨n, Finset.le_sup' f (by grind)⟩
  have h_inter_eq : ⋂ i, A i = ⋂ n, A (B n) := by
    ext x
    simp_rw [mem_iInter]
    refine ⟨fun hx n ↦ hx _, fun hx n ↦ ?_⟩
    obtain ⟨m, hm⟩ := hB n
    exact h_mono hm (hx m)
  exact h_inter_eq ▸ C.has_iInter _ (fun n ↦ hC _) (fun n m hnm ↦ h_mono (hB_mono hnm))
