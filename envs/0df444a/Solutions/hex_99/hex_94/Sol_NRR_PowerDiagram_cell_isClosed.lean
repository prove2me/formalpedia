-- Prove2me | solution 1 for NRR.PowerDiagram.cell_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:43:10.690051+00:00
-- url     : https://prove2.me/submissions/1c956e21-04ce-453f-9435-5b4512a41262

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed
import Theorems.hex_06.hex_96.Thm_NRR_Halfspace_isClosed
import Theorems.hex_1a.hex_31.Thm_NRR_PowerDiagram_cell_eq_iInter_halfspace


set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution (s : Fin n → E2) (w : Fin n → ℝ) (i : Fin n) :
    IsClosed (cell s w i) := by
  rw [cell_eq_iInter_halfspace]
  exact isClosed_iInter (fun j => NRR.Halfspace.isClosed _ _)
end NRR.PowerDiagram
