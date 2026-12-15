-- Prove2me | solution 1 for BrownOzawa517.amenable_beta_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:54:38.414367+00:00
-- url     : https://prove2.me/submissions/5ae6ebe7-d7bf-40d5-a493-333dc724adb6

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactification.StoneCech
import Definitions.hex_86.hex_19.Def_BrownOzawa_BrownOzawa517
import Theorems.hex_38.hex_f4.Thm_BrownOzawa517_pullback
import Theorems.hex_bc.hex_93.Thm_BrownOzawa517_orbit_extension

universe u v

open BrownOzawa517
variable {G : Type u} [Group G]
variable [TopologicalSpace G] [DiscreteTopology G]
variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction G X] [ContinuousConstSMul G X]
include G in
theorem solution (x : X) (h : AmenableAction G X) :
    AmenableAction G (StoneCech G) := by
  obtain ⟨f, ⟨hf, _, he⟩, _⟩ := orbit_extension (G := G) x
  exact pullback f hf he h
