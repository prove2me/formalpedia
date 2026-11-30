-- Prove2me | solution 1 for RealIntervals.connected_bddAbove_subset_contains_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:34:00.091525+00:00
-- url     : https://prove2.me/submissions/1373a882-0981-47f2-8ce7-d96a8be1cb55

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_4a.hex_e0.Thm_RealIntervals_ordconn_of_connected

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} {supX : ℝ} {x : ℝ}
    (conn : IsConnected X) (h_supX : IsLUB X supX) (xX : x ∈ X)
    : Ioo x supX ⊆ X := by
  intro y ⟨x_lt_y, y_lt_supX⟩
  by_cases h: ∃ z ∈ X, y ≤ z
  . rcases h with ⟨z, zX, y_le_z⟩
    have : Icc x z ⊆ X := ordconn_of_connected conn x xX z zX
    exact this ⟨LT.lt.le x_lt_y, y_le_z⟩
  . push Not at h
    have : y ∈ upperBounds X := fun z ↦ fun zX ↦ LT.lt.le (h z zX)
    have : supX ≤ y := h_supX.2 this
    linarith
end RealIntervals
