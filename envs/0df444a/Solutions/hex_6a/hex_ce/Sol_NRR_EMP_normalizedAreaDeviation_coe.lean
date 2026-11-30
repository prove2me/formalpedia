-- Prove2me | solution 1 for NRR.EMP.normalizedAreaDeviation_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:18:21.053701+00:00
-- url     : https://prove2.me/submissions/2296243a-1a7f-499c-8db2-e56420ec22e6

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (w : EMP.NormalizedWeightSpace n) :
    ((EMP.normalizedAreaDeviation K s hn hs w : EMP.NormalizedWeightSpace n) : Fin n → ℝ) =
      EMP.areaDeviation K s w.1 :=
  rfl
end NRR.EMP
