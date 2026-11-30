-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:32:57.342824+00:00
-- url     : https://prove2.me/submissions/464ac2bb-1c45-4f9e-a5ea-1310d5091a7d

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic

set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) : Convex ℝ (K : Set E) := K.convex'
end NRR.Geometry.ConvexBody
