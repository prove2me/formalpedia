-- Prove2me | solution 1 for Scott1972.ContinuousLattice.scottOpen_not_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T05:29:46.18885+00:00
-- url     : https://prove2.me/submissions/8d7ea4d3-ac16-46b0-af6d-31b3f5f83d84

import Definitions.hex_92.hex_e5.Def_Scott1972_ContinuousLattice_WayBelow
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Order.ScottTopology
import Mathlib.Order.DirSupClosed
import Definitions.hex_25.hex_0d.Def_Scott1972_ContinuousLattice_Specialization
import Theorems.hex_d7.hex_4f.Thm_Scott1972_ContinuousLattice_WayBelow_le_trans


set_option autoImplicit true
open Scott1972 Scott1972.ContinuousLattice
open Topology Set
universe u
variable {X : Type*} {D : Type u} [TopologicalSpace X] [CompleteLattice D]
variable {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)]
variable {x : ι → D} {L y : D}
namespace Scott1972.ContinuousLattice
theorem _root_.solution (L : D) : ScottOpen {z : D | ¬ z ≤ L} := by
  refine ⟨fun a b hab ha hb => ha (le_trans hab hb), fun S hSne hSdir hmem => ?_⟩
  by_contra hcon
  refine hmem (sSup_le fun s hs => ?_)
  by_contra hsL
  exact hcon ⟨s, hs, hsL⟩
end Scott1972.ContinuousLattice
