-- Prove2me | solution 1 for SquareMaximality.IsRectHull.vacancy_card_translate_to_origin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:03:10.335163+00:00
-- url     : https://prove2.me/submissions/01bacd0c-1ffa-4eb3-b1b1-333d41cae97e

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
import Theorems.hex_05.hex_50.Thm_SquareMaximality_IsRectHull_translate_to_origin
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_48.hex_d9.Thm_SquareMaximality_rectangle_sdiff_card_of_subset
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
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
namespace IsRectHull
theorem _root_.solution
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (hHull : IsRectHull S a b r s) :
    (rectangle 0 0 r s \ translateFinset (-a) (-b) S).card =
      (rectangle a b r s \ S).card := by
  rw [rectangle_sdiff_card_of_subset hHull.translate_to_origin.2.2.1,
    rectangle_sdiff_card_of_subset hHull.2.2.1]
  simp [translateFinset]
end IsRectHull
end SquareMaximality
