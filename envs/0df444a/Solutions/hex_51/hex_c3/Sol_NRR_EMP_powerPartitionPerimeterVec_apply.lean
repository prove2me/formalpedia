-- Prove2me | solution 1 for NRR.EMP.powerPartitionPerimeterVec_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:34:19.653654+00:00
-- url     : https://prove2.me/submissions/7ae7a85e-ea0e-477c-9a88-6e53e3061b2f

import Definitions.hex_97.hex_24.Def_NRR_EMP_PartitionFromPowerDiagram
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
import Definitions.hex_f3.hex_3c.Def_NRR_EMP_PowerPartitionPerimeter

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
namespace NRR
namespace EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n) (hK : 0 < K.area) (i : Fin n) :
    EMP.powerPartitionPerimeterVec K s hn hK i =
      perimeter ((EMP.powerPartition K s hn hK).piece i) := rfl
end EMP
end NRR
