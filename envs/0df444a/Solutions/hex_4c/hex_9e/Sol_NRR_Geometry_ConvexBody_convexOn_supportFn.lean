-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.convexOn_supportFn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:35:29.113307+00:00
-- url     : https://prove2.me/submissions/7dd69739-661b-4d02-bf36-6c6c252baa30

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
import Theorems.hex_e2.hex_c0.Thm_NRR_Geometry_ConvexBody_supportFn_smul
import Theorems.hex_b8.hex_80.Thm_NRR_Geometry_ConvexBody_supportFn_add_le

set_option autoImplicit true
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody Plane) :
    ConvexOn ℝ Set.univ K.supportFn := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ => ?_⟩
  calc K.supportFn (a • u + b • v)
      ≤ K.supportFn (a • u) + K.supportFn (b • v) := K.supportFn_add_le _ _
    _ = a • K.supportFn u + b • K.supportFn v := by
        rw [K.supportFn_smul ha, K.supportFn_smul hb, smul_eq_mul, smul_eq_mul]
end NRR.Geometry.ConvexBody
