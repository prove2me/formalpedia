-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:51:45.094562+00:00
-- url     : https://prove2.me/submissions/ffae14ff-0278-46b5-bf50-3a7d997cbaa5

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Theorems.hex_b9.hex_10.Thm_NRR_Geometry_ConvexBody_supportFunction_eq_sSup

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution {K L : ConvexBody E} (h : (K : Set E) = (L : Set E)) (u : E) :
    supportFunction K u = supportFunction L u := by
  rw [supportFunction_eq_sSup, supportFunction_eq_sSup, h]
end NRR.Geometry.ConvexBody
