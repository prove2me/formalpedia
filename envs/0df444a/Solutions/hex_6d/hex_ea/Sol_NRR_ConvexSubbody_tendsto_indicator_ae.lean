-- Prove2me | solution 1 for NRR.ConvexSubbody.tendsto_indicator_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:35:57.000657+00:00
-- url     : https://prove2.me/submissions/7114f57d-7ad0-4288-8638-61a38151c83f

import Mathlib
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
import Theorems.hex_32.hex_57.Thm_NRR_ConvexSubbody_eventually_mem_iff_of_not_mem_frontier
import Theorems.hex_87.hex_a2.Thm_NRR_ConvexSubbody_frontier_null


set_option autoImplicit true
open MeasureTheory
open Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution
    {α : Type*} {l : Filter α}
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C l (𝓝 C₀)) :
    ∀ᵐ x ∂volume,
      Tendsto
        (fun a =>
          ((C a).body : Set Plane).indicator (fun _ => (1 : ℝ)) x)
        l
        (𝓝
          ((C₀.body : Set Plane).indicator (fun _ => (1 : ℝ)) x)) := by
  have h_ae : ∀ᵐ x ∂volume, x ∉ frontier (C₀.body : Set Plane) :=
    MeasureTheory.compl_mem_ae_iff.mpr C₀.frontier_null
  filter_upwards [h_ae] with x hx
  have h_event : ∀ᶠ a in l, x ∈ (C a).body ↔ x ∈ C₀.body :=
    ConvexSubbody.eventually_mem_iff_of_not_mem_frontier hC hx
  apply tendsto_const_nhds.congr'
  filter_upwards [h_event] with a ha
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr ha.symm rfl rfl
end NRR.ConvexSubbody
