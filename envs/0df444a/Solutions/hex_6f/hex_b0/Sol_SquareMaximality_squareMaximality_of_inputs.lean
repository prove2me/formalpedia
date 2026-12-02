-- Prove2me | solution 1 for SquareMaximality.squareMaximality_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:05:37.10362+00:00
-- url     : https://prove2.me/submissions/c43a6c73-f836-4436-bb94-f19361b0d713

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
import Theorems.hex_2a.hex_4c.Thm_SquareMaximality_NormalizedHullPenalty_bound
import Theorems.hex_75.hex_7c.Thm_SquareMaximality_RectangularAreaPenalty_bound
import Theorems.hex_d3.hex_01.Thm_SquareMaximality_StrictRectangularAreaPenalty_bound
import Theorems.hex_8f.hex_28.Thm_SquareMaximality_exists_isRectHull_of_card_pos
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_9b.hex_aa.Thm_SquareMaximality_le_of_matching_penalties
import Theorems.hex_f5.hex_b8.Thm_SquareMaximality_nat_le_of_log_le
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_ff.hex_5b.Thm_SquareMaximality_rectangle_sdiff_card_of_card_sq
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_94.hex_3c.Thm_SquareMaximality_tauRect_pos
import Theorems.hex_43.hex_ea.Thm_SquareMaximality_tau_pos_iff_connected
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    {κ : ℝ} (inputs : MaximalityInputs κ)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S ≤ tauRect n n := by
  classical
  by_cases hconn : (inducedGrid S).Connected
  · have hScard : 0 < S.card := by
      rw [hcard]
      exact pow_pos hn 2
    obtain ⟨a, b, r, s, hHull⟩ := exists_isRectHull_of_card_pos S hScard
    have hr : 0 < r := hHull.1
    have hs : 0 < s := hHull.2.1
    have harea : n ^ 2 ≤ r * s := by
      rw [← hcard]
      calc
        S.card ≤ (rectangle a b r s).card := Finset.card_le_card hHull.2.2.1
        _ = r * s := rectangle_card a b r s
    have hgap : (rectangle a b r s \ S).card = r * s - n ^ 2 :=
      rectangle_sdiff_card_of_card_sq hHull.2.2.1 hcard
    have hhull := inputs.hullPenalty.bound hconn hHull
    rw [hgap] at hhull
    have hrect := inputs.rectangularPenalty.bound hn hr hs harea
    have hlog : Real.log (tau S : ℝ) ≤ Real.log (tauRect n n : ℝ) :=
      le_of_matching_penalties hhull hrect
    exact nat_le_of_log_le ((tau_pos_iff_connected S).2 hconn)
      (tauRect_pos hn hn) hlog
  · have hnotpos : ¬0 < tau S := by
      intro hpos
      exact hconn ((tau_pos_iff_connected S).1 hpos)
    have htau : tau S = 0 := Nat.eq_zero_of_not_pos hnotpos
    simp [htau]
end SquareMaximality
