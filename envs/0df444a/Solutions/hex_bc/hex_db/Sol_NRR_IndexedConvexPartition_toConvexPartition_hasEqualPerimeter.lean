-- Prove2me | solution 1 for NRR.IndexedConvexPartition.toConvexPartition_hasEqualPerimeter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:22:59.904246+00:00
-- url     : https://prove2.me/submissions/1b620adc-6b3c-4ee2-9372-6e3c5cb440c5

import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_ad.hex_d1.Def_NRR_PrimeRefinement_IndexedPartition

set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.IndexedConvexPartition
variable {K L : Body} {ι κ : Type*}
namespace NRR.IndexedConvexPartition
theorem _root_.solution
    [Fintype ι] (P : IndexedConvexPartition K ι)
    (hP : P.HasEqualPerimeter) :
    P.toConvexPartition.HasEqualPerimeter := by
  intro i j
  exact hP _ _
end NRR.IndexedConvexPartition
