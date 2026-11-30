-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.isClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:31:06.177049+00:00
-- url     : https://prove2.me/submissions/e75c5ce2-cf7e-4822-a8c7-e5239031ec79

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [Module ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    IsClosed (K : Set E) :=
  K.isCompact.isClosed
end NRR.Geometry.ConvexBody
