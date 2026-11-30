-- Prove2me | solution 1 for NRR.PowerDiagram.areaVec_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:53:49.496211+00:00
-- url     : https://prove2.me/submissions/f48b2c1b-7351-4870-bc20-2ad91002030d

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (i : Fin n) :
    areaVec K s w i = bodyCellArea K s w i := rfl
end NRR.PowerDiagram
