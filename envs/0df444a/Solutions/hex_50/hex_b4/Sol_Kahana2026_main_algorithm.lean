-- Prove2me | solution 1 for Kahana2026.main_algorithm
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:24:19.698416+00:00
-- url     : https://prove2.me/submissions/70d2ce64-54d9-406f-a9d0-0ea90cf400a4

import Theorems.hex_2b.hex_f7.Thm_Kahana2026_eligible_exists
import Theorems.hex_3b.hex_4a.Thm_Kahana2026_algorithm_of_eligible
import Mathlib

open Kahana2026

theorem solution {I : Type} [Fintype I] [Nonempty I] {m : ℕ} [NeZero m]
    {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a)
    (order : List (Outcome A)) (hall : ∀ c, c ∈ order) :
    ∃ c, algorithm u order = some c ∧ Eligible u c ∧
      (∀ b, Eligible u b → welfare u b ≤ welfare u c) ∧
      (∃ l r, order = l ++ c :: r ∧ ∀ b ∈ l, Eligible u b → welfare u b < welfare u c) ∧
      Prop1 u c ∧ RRS u c ∧ PO u c := by
  exact algorithm_of_eligible u hu order hall (eligible_exists u hu)
