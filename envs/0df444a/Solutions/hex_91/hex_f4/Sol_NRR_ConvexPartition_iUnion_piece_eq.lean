-- Prove2me | solution 1 for NRR.ConvexPartition.iUnion_piece_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:03:26.710137+00:00
-- url     : https://prove2.me/submissions/37e30741-431a-4e1e-ae98-24a84e828922

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition

set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.ConvexPartition
namespace NRR.ConvexPartition
theorem _root_.solution {K : Body} {n : ℕ} (P : ConvexPartition K n) :
    ⋃ i, (P.piece i : Set E2) = (K : Set E2) :=
  Set.Subset.antisymm (Set.iUnion_subset P.subset) P.covers
end NRR.ConvexPartition
