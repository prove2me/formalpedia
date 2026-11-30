-- Prove2me | solution 1 for MeasureTheory.MonotoneClass.has_iUnion_u0027__p2m_6449bdb3b398
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:20:33.938114+00:00
-- url     : https://prove2.me/submissions/9b5b7546-1226-4e81-a677-62644862ae80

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
    {A : β → Set α} (hC : ∀ i, C.Has (A i)) (h_mono : Monotone A) :
    C.Has (⋃ i, A i) := by
  have ⟨f, hf⟩ := exists_surjective_nat β
  have ⟨B, hB_mono, hB⟩ : ∃ i : ℕ → β, Monotone i ∧ ∀ b : β, ∃ n, b ≤ i n := by
    refine ⟨fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one f,
      fun n m hnm ↦ Finset.sup'_le _ _ fun i hi ↦ Finset.le_sup' f (by grind), fun b ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hf b
    exact ⟨n, Finset.le_sup' f (by grind)⟩
  have h_union_eq : ⋃ i, A i = ⋃ n, A (B n) := by
    ext x
    simp_rw [mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨B i, hi⟩⟩
    obtain ⟨n, hn⟩ := hB i
    exact ⟨n, h_mono hn hi⟩
  exact h_union_eq ▸ C.has_iUnion (fun n ↦ hC _) (fun n m hnm ↦ h_mono (hB_mono hnm))
