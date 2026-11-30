-- Prove2me | solution 1 for NRR.ConvexSubbody.tendsto_hausdorffDist_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:23:27.057219+00:00
-- url     : https://prove2.me/submissions/400b2da3-f138-42c5-a899-5d5d2687a82b

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
import Theorems.hex_48.hex_54.Thm_NRR_ConvexSubbody_dist_eq_hausdorffDist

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
    Tendsto (fun a => Metric.hausdorffDist ((C a).body : Set Plane) (C₀.body : Set Plane))
      l (𝓝 0) := by
  have h : Tendsto (fun a => dist (C a) C₀) l (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hC
  refine h.congr ?_
  intro a
  exact (dist_eq_hausdorffDist (C a) C₀).symm
end NRR.ConvexSubbody
