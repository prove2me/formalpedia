-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.isCompact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:32:53.445057+00:00
-- url     : https://prove2.me/submissions/fe82ab9e-7eb9-4f9c-ad55-8ffd116843bf

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic

set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) : IsCompact (K : Set E) := K.isCompact'
end NRR.Geometry.ConvexBody
