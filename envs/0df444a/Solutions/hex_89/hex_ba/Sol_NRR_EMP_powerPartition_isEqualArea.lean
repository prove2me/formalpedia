-- Prove2me | solution 1 for NRR.EMP.powerPartition_isEqualArea
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:37:03.527965+00:00
-- url     : https://prove2.me/submissions/c206c07b-7875-49c0-86d7-1b7919b3f82a

import Mathlib
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_3c.hex_b7.Def_NRR_EMP_PowerPartitionPieces
import Definitions.hex_97.hex_24.Def_NRR_EMP_PartitionFromPowerDiagram
import Theorems.hex_97.hex_32.Thm_NRR_EMP_powerPartitionPiece_area_eq


set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}
namespace NRR
namespace EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n) (hK : 0 < K.area) :
    (EMP.powerPartition K s hn hK).IsEqualArea := by
  intro i j
  show (EMP.powerPartitionPiece K s hn hK i).area
    = (EMP.powerPartitionPiece K s hn hK j).area
  rw [EMP.powerPartitionPiece_area_eq K s hn hK i,
    EMP.powerPartitionPiece_area_eq K s hn hK j]
end EMP
end NRR
