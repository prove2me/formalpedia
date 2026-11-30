-- Prove2me | solution 1 for NRR.sum_EMP_areaVec_eq_area
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:50:23.247474+00:00
-- url     : https://prove2.me/submissions/297b44d8-f801-484c-8ebc-e43ee00f84ed

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Theorems.hex_6b.hex_b5.Thm_NRR_PowerDiagram_sum_areaVec_eq_area


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
namespace NRR
theorem _root_.solution [NeZero n]
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hs : Function.Injective s) :
    ∑ i, EMP.areaVec K s w i = K.area :=
  NRR.PowerDiagram.sum_areaVec_eq_area K s w hs
end NRR
