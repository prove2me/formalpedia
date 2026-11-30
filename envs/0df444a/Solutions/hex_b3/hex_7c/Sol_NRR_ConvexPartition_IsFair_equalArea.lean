-- Prove2me | solution 1 for NRR.ConvexPartition.IsFair.equalArea
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:38.673843+00:00
-- url     : https://prove2.me/submissions/fa77070d-ecd1-47e2-bcc5-9c89c9a6cdcf

import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates

set_option autoImplicit true
open NRR
open NRR.ConvexPartition
variable {K : Body} {n : ℕ}
namespace NRR.ConvexPartition
namespace IsFair
theorem _root_.solution {P : ConvexPartition K n} (h : P.IsFair) : P.IsEqualArea := h.1
end IsFair
end NRR.ConvexPartition
