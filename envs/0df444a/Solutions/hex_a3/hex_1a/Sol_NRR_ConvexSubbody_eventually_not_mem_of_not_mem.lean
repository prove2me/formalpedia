-- Prove2me | solution 1 for NRR.ConvexSubbody.eventually_not_mem_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:07:13.84947+00:00
-- url     : https://prove2.me/submissions/c78aae2c-84e4-4e73-9ccc-ca3c81ec583f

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
    {α : Type*} {l : Filter α}
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C l (𝓝 C₀))
    {x : Plane} (hx : x ∉ (C₀.body : Set Plane)) :
    ∀ᶠ a in l, x ∉ ((C a).body : Set Plane) := by
  obtain ⟨d, hd_pos, hd⟩ : ∃ d > 0, Metric.infDist x (C₀.body : Set Plane) = d := by
    refine' ⟨ _, _, rfl ⟩;
    contrapose! hx;
    exact C₀.isCompact.isClosed.closure_subset_iff.mpr ( Set.Subset.refl _ ) ( Metric.mem_closure_iff.mpr fun ε εpos => by have := Metric.infDist_lt_iff ( C₀.nonempty ) |>.1 ( lt_of_le_of_lt hx εpos ) ; tauto );
  have h_dist : Tendsto (fun a => Metric.hausdorffDist ((C a).body : Set Plane) (C₀.body : Set Plane)) l (𝓝 0) := by
    convert ConvexSubbody.tendsto_hausdorffDist_zero hC using 1;
  filter_upwards [ h_dist.eventually ( gt_mem_nhds hd_pos ) ] with a ha;
  contrapose! ha;
  rw [ ← hd ];
  apply_rules [ Metric.infDist_le_hausdorffDist_of_mem ];
  apply_rules [ Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ];
  · exact ⟨ x, ha ⟩;
  · exact C₀.nonempty;
  · exact ( C a ).isCompact.isBounded;
  · exact C₀.isCompact.isBounded
end NRR.ConvexSubbody
