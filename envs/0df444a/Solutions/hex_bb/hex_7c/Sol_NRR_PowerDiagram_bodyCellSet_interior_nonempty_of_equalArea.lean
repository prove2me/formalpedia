-- Prove2me | solution 1 for NRR.PowerDiagram.bodyCellSet_interior_nonempty_of_equalArea
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:17:16.143129+00:00
-- url     : https://prove2.me/submissions/88a89dae-85bc-4537-934b-1d15388b692f

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Theorems.hex_3e.hex_fb.Thm_NRR_PowerDiagram_bodyCellArea_pos_of_equalArea
import Theorems.hex_4e.hex_6c.Thm_NRR_Geometry_ConvexBody_interior_nonempty_of_convex_compact_positive_area


set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hn : 0 < n)
    (hK : 0 < K.area)
    (hw : EMP.IsEqualAreaWeight K s w)
    (i : Fin n) :
    (interior (PowerDiagram.bodyCellSet K s w i)).Nonempty := by
  have harea : 0 < (volume (PowerDiagram.bodyCellSet K s w i)).toReal :=
    bodyCellArea_pos_of_equalArea K s w hn hK hw i
  exact NRR.Geometry.ConvexBody.interior_nonempty_of_convex_compact_positive_area
    (PowerDiagram.bodyCellSet_convex K s w i)
    (PowerDiagram.bodyCellSet_isCompact K s w i)
    harea
end NRR.PowerDiagram
