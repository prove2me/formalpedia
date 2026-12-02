-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.rectangle_extension_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:07:57.263589+00:00
-- url     : https://prove2.me/submissions/46c3effc-49b9-4951-8650-d082d243fc7a

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
import Theorems.hex_f6.hex_02.Thm_SquareMaximality_Rectangle_AnalyticInputs_rectangle_extension_strict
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
theorem _root_.solution (h : AnalyticInputs κ) {r s : ℕ}
    (hr : 0 < r) (hrs : r ≤ s) :
    Real.log (tauRect r s : ℝ) - Real.log (tauRect r r : ℝ) ≤
      κ * (r : ℝ) * ((s - r : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hrs with rfl | hrs
  · simp
  · exact le_of_lt (h.rectangle_extension_strict hr hrs)
end SquareMaximality.Rectangle.AnalyticInputs
