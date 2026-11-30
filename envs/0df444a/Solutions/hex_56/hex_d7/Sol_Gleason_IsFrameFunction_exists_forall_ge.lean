-- Prove2me | solution 1 for Gleason.IsFrameFunction.exists_forall_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:52:49.804708+00:00
-- url     : https://prove2.me/submissions/3eb898eb-d63f-44d8-8640-74311cbba95c

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Theorems.hex_8a.hex_f5.Thm_Gleason_IsFrameFunction_exists_forall_le
public import Theorems.hex_bc.hex_21.Thm_Gleason_IsFrameFunction_neg
public import Theorems.hex_1b.hex_33.Thm_Gleason_IsQuadraticLike_neg


set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction ℝ f W) {M m : ℝ}
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M)
    (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ f u) :
    ∃ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f p ≤ f u := by
  obtain ⟨p, hp, h⟩ := hf.neg.exists_forall_le (M := -m) (m := -M)
    (fun u hu => by linarith [hm u hu]) (fun u hu => by linarith [hM u hu])
  refine ⟨p, hp, fun u hu => ?_⟩
  have := h u hu
  linarith
end Gleason.IsFrameFunction
