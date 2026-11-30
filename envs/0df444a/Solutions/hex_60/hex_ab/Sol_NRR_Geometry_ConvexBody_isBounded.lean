-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.isBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:32:22.878355+00:00
-- url     : https://prove2.me/submissions/db2d5c08-bbd1-4dcf-a852-14d54b042c7a

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    Bornology.IsBounded (K : Set E) :=
  K.isCompact.isBounded
end NRR.Geometry.ConvexBody
