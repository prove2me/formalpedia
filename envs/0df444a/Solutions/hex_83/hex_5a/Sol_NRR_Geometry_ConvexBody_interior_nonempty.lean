-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.interior_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:32:09.48606+00:00
-- url     : https://prove2.me/submissions/9712d2e9-ac84-42b0-8e37-e7a0deeba6bc

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic

set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) : (interior (K : Set E)).Nonempty :=
  K.interior_nonempty'
end NRR.Geometry.ConvexBody
