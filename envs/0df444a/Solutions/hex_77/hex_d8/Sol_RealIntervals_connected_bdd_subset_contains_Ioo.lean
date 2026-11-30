-- Prove2me | solution 1 for RealIntervals.connected_bdd_subset_contains_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:35:20.532675+00:00
-- url     : https://prove2.me/submissions/0dda2b3a-f85a-49b1-a19e-95886f39e9f5

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_7b.hex_d3.Thm_RealIntervals_connected_bddAbove_subset_contains_Ioo
import Theorems.hex_c4.hex_cc.Thm_RealIntervals_connected_bddBelow_subset_contains_Ioo

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution
    {X : Set ℝ} {infX supX : ℝ}
    (conn : IsConnected X) (h_infX : IsGLB X infX) (h_supX : IsLUB X supX)
    : Ioo infX supX ⊆ X := by
  let ⟨z, zX⟩ := IsConnected.nonempty conn
  have h₁ : Ioo infX z ⊆ X := connected_bddBelow_subset_contains_Ioo conn h_infX zX
  have h₂ : Ioo z supX ⊆ X := connected_bddAbove_subset_contains_Ioo conn h_supX zX
  have h₃ : Ioo infX supX ⊆ Ioo infX z ∪ {z} ∪ Ioo z supX := by
    intro x ⟨infX_lt_x, x_lt_supX⟩
    rcases lt_trichotomy x z with (x_lt_z | x_eq_z | z_lt_z)
    . left; left
      exact ⟨infX_lt_x, x_lt_z⟩
    . left; right
      rw [mem_singleton_iff, x_eq_z]
    . right
      exact ⟨z_lt_z, x_lt_supX⟩
  have h₄ : Ioo infX z ∪ {z} ∪ Ioo z supX ⊆ X := by
    rintro x ((_ | x_eq_z) | _)
    . apply h₁; assumption
    . rw [mem_singleton_iff] at x_eq_z
      rw [x_eq_z]
      exact zX
    . apply h₂; assumption
  intro x x_Ioo
  exact h₄ (h₃ x_Ioo)
end RealIntervals
