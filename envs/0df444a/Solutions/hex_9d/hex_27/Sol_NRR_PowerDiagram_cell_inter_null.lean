-- Prove2me | solution 1 for NRR.PowerDiagram.cell_inter_null
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:14:47.346501+00:00
-- url     : https://prove2.me/submissions/466c8ce8-9835-4435-b6cf-377532c36aaf

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
import Theorems.hex_7d.hex_17.Thm_NRR_PowerDiagram_cell_inter_subset_bisector
import Theorems.hex_09.hex_5d.Thm_NRR_Halfspace_hyperplane_null


set_option autoImplicit true
open NRR MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution (s : Fin n → E2) (w : Fin n → ℝ) {i j : Fin n}
    (hij : sepNormal s i j ≠ 0) :
    volume (cell s w i ∩ cell s w j) = 0 := by
  convert MeasureTheory.measure_mono_null ( cell_inter_subset_bisector s w ) ( NRR.Halfspace.hyperplane_null hij ( sepOffset s w i j ) ) using 1
end NRR.PowerDiagram
