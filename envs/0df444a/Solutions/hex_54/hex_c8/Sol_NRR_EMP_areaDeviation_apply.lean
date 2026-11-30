-- Prove2me | solution 1 for NRR.EMP.areaDeviation_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:06:39.858245+00:00
-- url     : https://prove2.me/submissions/2b522fe2-bd63-4d7e-871a-7e6020f1d20e

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (i : Fin n) :
    areaDeviation K s w i = EMP.areaVec K s w i - EMP.equalAreaTarget K n i := rfl
end NRR.EMP
