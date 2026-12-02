-- Prove2me | solution 1 for SquareMaximality.IsRectHull.tau_translate_to_origin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:30.226425+00:00
-- url     : https://prove2.me/submissions/2870156d-35b2-49a0-990f-01e2444ecd1e

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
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
    (_hHull : IsRectHull S a b r s) :
    tau (translateFinset (-a) (-b) S) = tau S := by
  simp
end IsRectHull
end SquareMaximality
