-- Prove2me | solution 1 for NRR.EMP.powerPartitionPiece_area_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:35:51.101993+00:00
-- url     : https://prove2.me/submissions/6c5dea9e-0c5e-44a6-a1df-231450b58f0d

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_3c.hex_b7.Def_NRR_EMP_PowerPartitionPieces
import Theorems.hex_76.hex_a1.Thm_NRR_EMP_powerPartitionPiece_area
import Theorems.hex_4f.hex_ca.Thm_NRR_EMP_normalizedWeight_isEqualArea


set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}
namespace NRR
namespace EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n)
    (hK : 0 < K.area) (i : Fin n) :
    (EMP.powerPartitionPiece K s hn hK i).area = K.area / n := by
  rw [EMP.powerPartitionPiece_area]
  exact EMP.normalizedWeight_isEqualArea K s.pts hn s.injective_pts i
end EMP
end NRR
