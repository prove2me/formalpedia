-- Prove2me | solution 1 for NRR.ConvexSubbody.mem_limit_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:09:08.825235+00:00
-- url     : https://prove2.me/submissions/8b867af4-14ae-4130-bf2e-52703090750c

import Mathlib
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_7b.hex_39.Thm_NRR_ConvexSubbody_nonempty
import Theorems.hex_54.hex_77.Thm_NRR_ConvexSubbody_tendsto_hausdorffDist_zero
import Theorems.hex_60.hex_ab.Thm_NRR_Geometry_ConvexBody_isBounded
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty


set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution
    {α : Type*} {l : Filter α} [NeBot l]
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    {x : α → Plane} {x₀ : Plane}
    (hC : Tendsto C l (𝓝 C₀))
    (hx : Tendsto x l (𝓝 x₀))
    (hmem : ∀ᶠ a in l, x a ∈ ((C a).body : Set Plane)) :
    x₀ ∈ (C₀.body : Set Plane) := by
  -- Since $C₀$ is closed, it suffices to show that $x₀$ is a limit point of $C₀$.
  have h_limit_point : x₀ ∈ closure (C₀.body : Set Plane) := by
    have h_limit_point : ∀ᶠ a in l, Metric.infDist (x a) (C₀.body : Set Plane) ≤ Metric.hausdorffDist (C a).body (C₀.body : Set Plane) := by
      filter_upwards [ hmem ] with a ha;
      apply_rules [ Metric.infDist_le_hausdorffDist_of_mem ];
      apply_rules [ Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ];
      · exact ⟨ _, ha ⟩;
      · exact C₀.nonempty;
      · exact ( C a ).isCompact.isBounded;
      · exact C₀.isCompact.isBounded;
    have h_limit_point : Metric.infDist x₀ (C₀.body : Set Plane) ≤ 0 := by
      have h_limit_point : Filter.Tendsto (fun a => Metric.infDist (x a) (C₀.body : Set Plane)) l (nhds (Metric.infDist x₀ (C₀.body : Set Plane))) := by
        exact Metric.continuous_infDist_pt _ |> Continuous.continuousAt |> fun h => h.tendsto.comp hx;
      have h_limit_point : Filter.Tendsto (fun a => Metric.hausdorffDist (C a).body (C₀.body : Set Plane)) l (nhds 0) := by
        convert ConvexSubbody.tendsto_hausdorffDist_zero hC using 1;
      exact le_of_tendsto_of_tendsto ‹_› ‹_› ( by filter_upwards [ ‹∀ᶠ a in l, infDist ( x a ) ( C₀.body : Set Plane ) ≤ hausdorffDist ( C a |> ConvexSubbody.body ) ( C₀.body : Set Plane ) › ] with a ha using ha );
    rw [ Metric.mem_closure_iff_infDist_zero ];
    · exact le_antisymm h_limit_point ( Metric.infDist_nonneg );
    · exact C₀.nonempty;
  exact C₀.isCompact.isClosed.closure_subset h_limit_point
end NRR.ConvexSubbody
