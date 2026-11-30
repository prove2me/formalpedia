-- Prove2me | solution 1 for Gleason.rot_mem_equator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:51:13.332874+00:00
-- url     : https://prove2.me/submissions/0789dc27-6ad6-4e6e-adb2-370a9cc0a9cc

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Theorems.hex_a2.hex_63.Thm_Gleason_inner_cross_left
public import Theorems.hex_21.hex_31.Thm_Gleason_norm_cross_of_orthonormal


set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1)
include hp
namespace Gleason
theorem _root_.solution {e : EuclideanSpace ℝ (Fin 3)} (he : e ∈ equator p) :
    rot p e ∈ equator p := by
  have h : rot p e = cross p e := by rw [rot, he.2, zero_smul, zero_add]
  rw [h]
  exact ⟨norm_cross_of_orthonormal hp he.1 he.2, inner_cross_left p e⟩
end Gleason
