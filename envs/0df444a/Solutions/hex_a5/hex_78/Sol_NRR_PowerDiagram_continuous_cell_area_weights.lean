-- Prove2me | solution 1 for NRR.PowerDiagram.continuous_cell_area_weights
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:39:30.686211+00:00
-- url     : https://prove2.me/submissions/6759b25a-f4c1-4f15-bcf6-c15a7175706a

import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_6d.hex_47.Def_NRR_PowerDiagram
import Theorems.hex_56.hex_be.Thm_NRR_PowerDiagram_continuous_bodyCellArea_weights


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (i : Fin n)
    (hs : ∀ j, j ≠ i → s j ≠ s i) :
    Continuous fun w : Fin n → ℝ => bodyCellArea K s w i :=
  continuous_bodyCellArea_weights K s i hs
end NRR.PowerDiagram
