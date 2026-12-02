-- Prove2me | solution 1 for SquareMaximality.Boundary.horizontal_window_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:16:16.499691+00:00
-- url     : https://prove2.me/submissions/f6b77a3b-e106-40a7-aaa7-37c046ecc071

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Theorems.hex_54.hex_7d.Thm_SquareMaximality_Boundary_row_subset_line
import Theorems.hex_cf.hex_56.Thm_SquareMaximality_Boundary_sum_card_rows
import Theorems.hex_cc.hex_cd.Thm_SquareMaximality_Windows_one_dimensional_window


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution (R S p : ℕ) (V : Finset LatticePoint)
    (hV : V ⊆ grid R S) (hp : p ≤ R) :
    (horizontalWindowStarts R S p V).card ≤
      V.card + p * horizontalInternalRunCount R S V := by
  rw [horizontalWindowStarts, Finset.card_sigma]
  have hrow : ∀ y ∈ line S,
      (meetingWindowStarts R p (row R V y)).card ≤
        (row R V y).card + p * (internalRunStarts R (row R V y)).card := by
    intro y hy
    exact one_dimensional_window R p (row R V y) (row_subset_line R V y) hp
  calc
    (∑ y ∈ line S, (meetingWindowStarts R p (row R V y)).card) ≤
        ∑ y ∈ line S,
          ((row R V y).card + p * (internalRunStarts R (row R V y)).card) :=
      Finset.sum_le_sum hrow
    _ = (∑ y ∈ line S, (row R V y).card) +
        p * ∑ y ∈ line S, (internalRunStarts R (row R V y)).card := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = V.card + p * horizontalInternalRunCount R S V := by
      rw [sum_card_rows R S V hV]
      rfl
end SquareMaximality.Boundary
