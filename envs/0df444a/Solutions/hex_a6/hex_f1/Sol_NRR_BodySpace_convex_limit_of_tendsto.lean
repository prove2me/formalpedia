-- Prove2me | solution 1 for NRR.BodySpace.convex_limit_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:14:58.924054+00:00
-- url     : https://prove2.me/submissions/585499fb-ee0f-431d-a54c-3a7962162377

import Mathlib
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Theorems.hex_17.hex_54.Thm_NRR_BodySpace_mem_limit_of_tendsto_nonemptyCompacts
import Theorems.hex_fa.hex_23.Thm_NRR_BodySpace_exists_tendsto_points_of_tendsto_nonemptyCompacts

set_option autoImplicit true
open MeasureTheory Metric Filter Topology EMetric
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {C : ℕ → TopologicalSpace.NonemptyCompacts Plane}
variable {C₀ : TopologicalSpace.NonemptyCompacts Plane}
namespace NRR.BodySpace
theorem _root_.solution
    (hC : Tendsto C atTop (𝓝 C₀))
    (hconv : ∀ m, Convex ℝ (C m : Set Plane)) :
    Convex ℝ (C₀ : Set Plane) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  obtain ⟨xs, hxmem, hxt⟩ := exists_tendsto_points_of_tendsto_nonemptyCompacts hC hx
  obtain ⟨ys, hymem, hyt⟩ := exists_tendsto_points_of_tendsto_nonemptyCompacts hC hy
  refine mem_limit_of_tendsto_nonemptyCompacts (x := fun m => a • xs m + b • ys m)
    (x₀ := a • x + b • y) hC ((hxt.const_smul a).add (hyt.const_smul b)) (fun m => ?_)
  exact hconv m (hxmem m) (hymem m) ha.le hb.le hab
end NRR.BodySpace
