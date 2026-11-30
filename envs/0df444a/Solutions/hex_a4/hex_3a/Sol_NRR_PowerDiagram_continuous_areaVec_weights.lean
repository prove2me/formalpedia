-- Prove2me | solution 1 for NRR.PowerDiagram.continuous_areaVec_weights
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:42:17.917145+00:00
-- url     : https://prove2.me/submissions/a51ff1e4-13f7-462f-810f-0bb5afd1f511

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Theorems.hex_56.hex_be.Thm_NRR_PowerDiagram_continuous_bodyCellArea_weights


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (hs : Function.Injective s) :
    Continuous fun w : Fin n → ℝ => areaVec K s w := by
  refine continuous_pi fun i => ?_
  exact continuous_bodyCellArea_weights K s i (fun j hj => fun h => hj (hs h))
end NRR.PowerDiagram
