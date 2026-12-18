-- Prove2me | solution 1 for Kahana2026.main_joint
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:25:21.545593+00:00
-- url     : https://prove2.me/submissions/7bfb665b-26e9-4259-a9a7-0d8a2a1edf1d

import Theorems.hex_50.hex_b4.Thm_Kahana2026_main_algorithm
import Mathlib

open Kahana2026

theorem solution {I : Type} [Fintype I] [Nonempty I] {m : ℕ} [NeZero m]
    {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a) :
    ∃ c : Outcome A, Prop1 u c ∧ RRS u c ∧ PO u c := by
  classical
  obtain ⟨c, _, _, _, _, fair⟩ := main_algorithm u hu (Finset.univ.toList) (by simp)
  exact ⟨c, fair⟩
