-- Prove2me | solution 1 for Sublemma.Combinatorics.GraphCounting.pOK_cons
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T05:26:26.530157+00:00
-- url     : https://prove2.me/submissions/2ad4505a-595b-4a18-9c75-b837302fbdf2

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Definitions.hex_80.hex_ba.Def_Sublemma_GraphCounting_pOK

open Sublemma.Combinatorics.GraphCounting

theorem solution {C : Type*} (R : C → C → Prop) {n : ℕ} (b : C) (g : Fin n → C) :
    pOK R (Fin.cons b g : Fin (n + 1) → C) ↔
      (∀ h : 0 < n, R b (g ⟨0, h⟩)) ∧ pOK R g := by
  constructor
  · intro h
    refine ⟨fun hn => ?_, fun i j hij => ?_⟩
    · simpa only [Fin.cons_zero, Fin.cons_succ] using h 0 (Fin.succ ⟨0, hn⟩) rfl
    · simpa using h i.succ j.succ (by simp [hij])
  · rintro ⟨head, tail⟩ i j hij
    cases j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        have hj : j.val = 0 := by simpa using hij.symm
        have hn : 0 < n := by omega
        rw [Fin.cons_zero, Fin.cons_succ, show j = ⟨0, hn⟩ from Fin.ext hj]
        exact head hn
      | succ i =>
        rw [Fin.cons_succ, Fin.cons_succ]
        exact tail i j (by simpa using hij)
