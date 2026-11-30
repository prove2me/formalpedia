-- Prove2me | solution 1 for NRR.IndexedConvexPartition.castBody_hasEqualPerimeter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:42:37.034547+00:00
-- url     : https://prove2.me/submissions/c574fe4a-fe6f-4f4f-b5a7-ab09390abe41

import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_ad.hex_d1.Def_NRR_PrimeRefinement_IndexedPartition

set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.IndexedConvexPartition
variable {K L : Body} {ι κ : Type*}
namespace NRR.IndexedConvexPartition
theorem _root_.solution
    (h : K = L) (P : IndexedConvexPartition K ι) :
    (P.castBody h).HasEqualPerimeter ↔ P.HasEqualPerimeter := by
  cases h
  rfl
end NRR.IndexedConvexPartition
