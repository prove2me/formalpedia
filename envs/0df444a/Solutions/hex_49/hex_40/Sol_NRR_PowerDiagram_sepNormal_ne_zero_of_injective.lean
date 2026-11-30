-- Prove2me | solution 1 for NRR.PowerDiagram.sepNormal_ne_zero_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:24:35.323245+00:00
-- url     : https://prove2.me/submissions/052a2f60-f7d1-4b57-ad63-b590c54120cf

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition

set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution (s : Fin n → E2) (hs : Function.Injective s)
    {i j : Fin n} (hij : i ≠ j) :
    sepNormal s i j ≠ 0 :=
  smul_ne_zero (by norm_num) (sub_ne_zero.mpr fun h => hij (hs h).symm)
end NRR.PowerDiagram
