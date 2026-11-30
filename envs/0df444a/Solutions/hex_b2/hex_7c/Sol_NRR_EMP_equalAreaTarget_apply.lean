-- Prove2me | solution 1 for NRR.EMP.equalAreaTarget_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:06:38.378921+00:00
-- url     : https://prove2.me/submissions/fb812b08-b5f6-4f60-bcf0-ae9c601f96f9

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
    (K : Geometry.ConvexBody Plane) (n : ℕ) (i : Fin n) :
    equalAreaTarget K n i = K.area / n := rfl
end NRR.EMP
