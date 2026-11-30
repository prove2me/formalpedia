-- Prove2me | solution 1 for NRR.perimeterNiceMV_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:12.511986+00:00
-- url     : https://prove2.me/submissions/78b36065-f580-46db-b28f-6d16524d93c9

import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_2e.hex_ab.Def_NRR_Multivalued_PerimeterObservable
import Theorems.hex_5a.hex_da.Thm_NRR_NiceMV_ofObservable_zero_iff


set_option autoImplicit true
open NRR.Geometry
open NRR
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR
theorem _root_.solution
    (hA : 0 < A) (C : BodySpace K A) (t : SignedInterval) :
    (perimeterNiceMV K A hA).Zero C t ↔
      (t : ℝ) = normalizedPerimeter K A hA C :=
  NiceMV.ofObservable_zero_iff _ _ C t
end NRR
