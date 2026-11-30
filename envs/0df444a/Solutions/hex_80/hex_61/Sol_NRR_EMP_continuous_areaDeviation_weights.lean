-- Prove2me | solution 1 for NRR.EMP.continuous_areaDeviation_weights
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:04:37.930536+00:00
-- url     : https://prove2.me/submissions/727d6548-eff8-4781-87c8-1240bd8abed6

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Theorems.hex_39.hex_df.Thm_NRR_continuous_EMP_areaVec_weights


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (hs : Function.Injective s) :
    Continuous fun w : Fin n → ℝ => EMP.areaDeviation K s w := by
  exact (continuous_EMP_areaVec_weights K s hs).sub continuous_const
end NRR.EMP
