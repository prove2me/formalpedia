-- Prove2me | solution 1 for NRR.EMP.areaVec_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:08:09.239868+00:00
-- url     : https://prove2.me/submissions/5961d5b1-f2ab-4679-8688-ced436f59fd0

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (i : Fin n) :
    areaVec K s w i = NRR.PowerDiagram.areaVec K s w i := rfl
end NRR.EMP
