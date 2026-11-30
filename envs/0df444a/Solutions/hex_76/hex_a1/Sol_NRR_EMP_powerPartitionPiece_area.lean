-- Prove2me | solution 1 for NRR.EMP.powerPartitionPiece_area
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:35:02.008631+00:00
-- url     : https://prove2.me/submissions/9ce5b533-4f80-4099-85ef-6a5b8b6522c8

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_3c.hex_b7.Def_NRR_EMP_PowerPartitionPieces

set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}
namespace NRR
namespace EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n)
    (hK : 0 < K.area) (i : Fin n) :
    (EMP.powerPartitionPiece K s hn hK i).area =
      PowerDiagram.bodyCellArea K s.pts
        (EMP.normalizedWeight K s.pts hn s.injective_pts) i := rfl
end EMP
end NRR
