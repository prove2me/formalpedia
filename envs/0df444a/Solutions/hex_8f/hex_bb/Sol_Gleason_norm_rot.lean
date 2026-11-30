-- Prove2me | solution 1 for Gleason.norm_rot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:45:43.279829+00:00
-- url     : https://prove2.me/submissions/75d407ae-2ea9-4992-a44b-601d6b5816d4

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
variable {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1)
include hp
namespace Gleason
theorem _root_.solution {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) : ‖rot p s‖ = 1 := by
  refine norm_eq_one_of_real_inner_self ?_
  rw [inner_rot_rot hp, real_inner_self_eq_norm_sq, hs]; norm_num
end Gleason
