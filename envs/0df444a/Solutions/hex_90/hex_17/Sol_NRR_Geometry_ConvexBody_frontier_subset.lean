-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.frontier_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:53:52.789414+00:00
-- url     : https://prove2.me/submissions/7ec90a84-dfe8-4779-972c-dfe2316d6d3c

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [Module ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    frontier (K : Set E) ⊆ (K : Set E) :=
  K.isClosed.frontier_subset
end NRR.Geometry.ConvexBody
