-- Prove2me | solution 1 for Gleason.symmetrise_equator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:10.164424+00:00
-- url     : https://prove2.me/submissions/268809c8-0362-48e8-80d8-13027c0d59e4

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Theorems.hex_74.hex_a5.Thm_Gleason_rot_mem_equator
public import Theorems.hex_0d.hex_f8.Thm_Gleason_inner_rot_of_equator
public import Theorems.hex_36.hex_9c.Thm_Gleason_IsFrameFunction_four_point


set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {g : EuclideanSpace ℝ (Fin 3) → ℝ} {W m M : ℝ}
namespace Gleason
theorem _root_.solution (hg : IsFrameFunction ℝ g W) (hp : ‖p‖ = 1)
    {e e' : EuclideanSpace ℝ (Fin 3)} (he : e ∈ equator p) (he' : e' ∈ equator p) :
    symmetrise p g e = symmetrise p g e' := by
  have hre := rot_mem_equator hp he
  have hre' := rot_mem_equator hp he'
  exact hg.four_point hp he.1 hre.1 he'.1 hre'.1 (by rw [real_inner_comm]; exact he.2)
    (by rw [real_inner_comm]; exact hre.2) (by rw [real_inner_comm]; exact he'.2)
    (by rw [real_inner_comm]; exact hre'.2) (inner_rot_of_equator he) (inner_rot_of_equator he')
end Gleason
