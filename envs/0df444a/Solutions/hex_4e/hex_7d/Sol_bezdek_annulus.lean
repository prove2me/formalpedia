-- Prove2me | solution 1 for bezdek_annulus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:18.802536+00:00
-- url     : https://prove2.me/submissions/65e664f6-c84d-4b70-bd31-b582fe23cdaa

module
public import Mathlib
public import Definitions.hex_11.hex_2c.Def_PlanksLean_Overlap_Main
public import Definitions.hex_75.hex_e2.Def_PlanksLean_Solution
public import Theorems.hex_09.hex_96.Thm_bezdek_annulus_of_overlapTheorem
public import Theorems.hex_94.hex_61.Thm_Annulus_overlap_theorem


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators InnerProductSpace
theorem _root_.solution :
    ∃ r : ℝ,
      0 < r ∧
      ∀ {n : ℕ}
        (u : Fin n → Plane)
        (a w : Fin n → ℝ),
        (∀ i, ‖u i‖ = 1) →
        (∀ i, 0 ≤ w i) →
        (∀ x : Plane,
          r ≤ ‖x‖ →
          ‖x‖ ≤ 1 →
          ∃ i,
            |⟪x, u i⟫_ℝ - a i| ≤ w i / 2) →
        2 ≤ ∑ i, w i := by
  obtain ⟨c, hc, hov⟩ := Annulus.overlap_theorem
  exact bezdek_annulus_of_overlapTheorem hc hov
