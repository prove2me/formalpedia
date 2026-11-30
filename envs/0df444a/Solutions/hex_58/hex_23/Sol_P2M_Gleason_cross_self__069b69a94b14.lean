-- Prove2me | solution 1 for P2M_Gleason_cross_self__069b69a94b14
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:50:45.874454+00:00
-- url     : https://prove2.me/submissions/5e68503b-50c5-4f92-825d-0d26ee4f6278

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
namespace Gleason
theorem _root_.solution (v : EuclideanSpace ℝ (Fin 3)) : cross v v = 0 := by
  rw [cross, cross_self]; rfl
end Gleason
