-- Prove2me | solution 1 for NRR.PowerDiagram.bodyCellSet_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:39:11.165298+00:00
-- url     : https://prove2.me/submissions/8bdd7a61-f2db-48dc-b11c-6fdb004f091d

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells

set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (i : Fin n) :
    bodyCellSet K s w i = (K : Set Plane) ∩ cell s w i := rfl
end NRR.PowerDiagram
