-- Prove2me | solution 1 for Gleason.symmetrise_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:10:23.395434+00:00
-- url     : https://prove2.me/submissions/bc4f4cf1-faf9-4ffb-a6b2-fc29ecbd2dfd

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Theorems.hex_8f.hex_bb.Thm_Gleason_norm_rot

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {g : EuclideanSpace ℝ (Fin 3) → ℝ} {W m M : ℝ}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → g u ≤ M)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) : symmetrise p g s ≤ 2 * M := by
  have := hM s hs
  have := hM _ (norm_rot hp hs)
  rw [symmetrise]; linarith
end Gleason
