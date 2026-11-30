-- Prove2me | solution 1 for NRR.PowerDiagram.bodyCellSet_inter_null
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:34:56.840633+00:00
-- url     : https://prove2.me/submissions/24d2b537-d687-42c1-82d3-075d968cc39c

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Theorems.hex_49.hex_40.Thm_NRR_PowerDiagram_sepNormal_ne_zero_of_injective
import Theorems.hex_9d.hex_27.Thm_NRR_PowerDiagram_cell_inter_null


set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hs : Function.Injective s) {i j : Fin n} (hij : i ≠ j) :
    volume (bodyCellSet K s w i ∩ bodyCellSet K s w j) = 0 := by
  refine measure_mono_null ?_ (cell_inter_null s w (sepNormal_ne_zero_of_injective s hs hij))
  exact Set.inter_subset_inter Set.inter_subset_right Set.inter_subset_right
end NRR.PowerDiagram
