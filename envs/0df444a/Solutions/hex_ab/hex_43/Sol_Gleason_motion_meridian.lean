-- Prove2me | solution 1 for Gleason.motion_meridian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:11.952803+00:00
-- url     : https://prove2.me/submissions/febbfe20-99b3-48e5-a79d-95b8c489610d

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
variable {p e₀ e₁ q : EuclideanSpace ℝ (Fin 3)}
namespace Gleason
theorem _root_.solution (he : Orthonormal ℝ ![p, e₀, e₁]) (hq : ‖q‖ = 1) (hpq : 0 < ⟪p, q⟫_ℝ)
    (hqp : q ≠ p) :
    motion p e₀ e₁ q (lift p (tangent e₀ e₁ (meridianParam p q : ℂ))) = p := by
  unfold motion
  rw [dif_pos ⟨he, hq, hpq, hqp⟩]
  exact (Classical.choose_spec (exists_motion he hq hpq hqp)).2.2
end Gleason
