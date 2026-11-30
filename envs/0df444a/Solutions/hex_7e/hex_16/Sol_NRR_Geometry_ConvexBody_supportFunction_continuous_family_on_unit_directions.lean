-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_continuous_family_on_unit_directions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:10:47.431001+00:00
-- url     : https://prove2.me/submissions/969a725c-a955-4ffa-a56b-1da11fb57236

import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    {K : α → ConvexBody E} (hK : SupportFunctionContinuousFamily K) :
    Continuous fun p : α × (Metric.sphere (0 : E) 1) =>
      supportFunction (K p.1) (p.2 : E) :=
  hK.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
end NRR.Geometry.ConvexBody
