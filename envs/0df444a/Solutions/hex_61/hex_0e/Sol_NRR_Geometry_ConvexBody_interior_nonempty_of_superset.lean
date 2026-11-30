-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.interior_nonempty_of_superset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:03:16.111156+00:00
-- url     : https://prove2.me/submissions/d81f4cbc-ee74-4cd0-8555-9f7acccf8ec6

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Theorems.hex_83.hex_5a.Thm_NRR_Geometry_ConvexBody_interior_nonempty


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) {s : Set E}
    (hKs : (K : Set E) ⊆ s) :
    (interior s).Nonempty :=
  K.interior_nonempty.mono (interior_mono hKs)
end NRR.Geometry.ConvexBody
