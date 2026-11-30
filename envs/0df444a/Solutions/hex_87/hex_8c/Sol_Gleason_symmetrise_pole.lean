-- Prove2me | solution 1 for Gleason.symmetrise_pole
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:00:31.786982+00:00
-- url     : https://prove2.me/submissions/7c50243c-6518-469a-9b81-502651cc348e

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Theorems.hex_86.hex_ba.Thm_Gleason_rot_pole

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {g : EuclideanSpace ℝ (Fin 3) → ℝ} {W m M : ℝ}
namespace Gleason
theorem _root_.solution (hp : ‖p‖ = 1) : symmetrise p g p = 2 * g p := by
  rw [symmetrise, rot_pole hp]; ring
end Gleason
