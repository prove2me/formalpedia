-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.second_branch_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:10.216739+00:00
-- url     : https://prove2.me/submissions/6d4c566b-99b2-4430-a421-850a07145648

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
import Theorems.hex_60.hex_db.Thm_SquareMaximality_Rectangle_AnalyticInputs_square_growth_strict
import Theorems.hex_f6.hex_02.Thm_SquareMaximality_Rectangle_AnalyticInputs_rectangle_extension_strict
import Theorems.hex_81.hex_bd.Thm_SquareMaximality_Rectangle_AnalyticInputs_rectangle_extension_le
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)
namespace SquareMaximality.Rectangle.AnalyticInputs
theorem _root_.solution (h : AnalyticInputs κ) {n r s : ℕ}
    (hn : 0 < n) (hnr : n ≤ r) (hrs : r ≤ s)
    (harea : n ^ 2 ≤ r * s) (hne : (r, s) ≠ (n, n)) :
    Real.log (tauRect r s : ℝ) - Real.log (tauRect n n : ℝ) <
      κ * ((r * s - n ^ 2 : ℕ) : ℝ) := by
  have hr : 0 < r := lt_of_lt_of_le hn hnr
  have hdelta :
      ((r * s - n ^ 2 : ℕ) : ℝ) =
        ((r : ℝ) ^ 2 - (n : ℝ) ^ 2) +
          (r : ℝ) * ((s - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub harea, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hrs]
    ring
  by_cases hrn : r = n
  · subst r
    have hns : n < s := by
      apply lt_of_le_of_ne hrs
      intro hsn
      apply hne
      simp [hsn]
    have hext := h.rectangle_extension_strict hn hns
    rw [hdelta]
    simpa [mul_assoc] using hext
  · have hnrlt : n < r := lt_of_le_of_ne hnr (Ne.symm hrn)
    have hsquare := h.square_growth_strict hn hnrlt
    have hext := h.rectangle_extension_le hr hrs
    calc
      Real.log (tauRect r s : ℝ) - Real.log (tauRect n n : ℝ) =
          (Real.log (tauRect r r : ℝ) - Real.log (tauRect n n : ℝ)) +
            (Real.log (tauRect r s : ℝ) - Real.log (tauRect r r : ℝ)) := by ring
      _ < κ * ((r : ℝ) ^ 2 - (n : ℝ) ^ 2) +
            κ * (r : ℝ) * ((s - r : ℕ) : ℝ) :=
              add_lt_add_of_lt_of_le hsquare hext
      _ = κ * ((r * s - n ^ 2 : ℕ) : ℝ) := by rw [hdelta]; ring
end SquareMaximality.Rectangle.AnalyticInputs
