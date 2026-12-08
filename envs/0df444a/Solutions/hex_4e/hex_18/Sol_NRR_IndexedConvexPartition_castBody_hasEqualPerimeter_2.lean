-- Prove2me | solution 2 for NRR.IndexedConvexPartition.castBody_hasEqualPerimeter
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:03:55.065718+00:00
-- url     : https://prove2.me/submissions/fd10add0-6c39-4cca-868b-fc9522803851

import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_ad.hex_d1.Def_NRR_PrimeRefinement_IndexedPartition
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.IndexedConvexPartition
variable {K L : Body} {ι κ : Type*}
theorem solution
    (h : K = L) (P : IndexedConvexPartition K ι) :
    (P.castBody h).HasEqualPerimeter ↔ P.HasEqualPerimeter := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold P.castBody; try unfold HasEqualPerimeter; try unfold P.HasEqualPerimeter; first | tauto | simp_all | grind | aesop)
