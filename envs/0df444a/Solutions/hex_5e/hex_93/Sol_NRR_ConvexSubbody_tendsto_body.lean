-- Prove2me | solution 1 for NRR.ConvexSubbody.tendsto_body
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:05:38.318041+00:00
-- url     : https://prove2.me/submissions/b92fc7a0-fe0f-4080-b69e-555c5dd456c5

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
import Theorems.hex_fd.hex_ca.Thm_NRR_ConvexSubbody_continuous_toNonemptyCompacts

set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution
    {α : Type*} {l : Filter α}
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C l (𝓝 C₀)) :
    Tendsto (fun a => (C a).toNonemptyCompacts) l (𝓝 C₀.toNonemptyCompacts) :=
  (continuous_toNonemptyCompacts.tendsto C₀).comp hC
end NRR.ConvexSubbody
