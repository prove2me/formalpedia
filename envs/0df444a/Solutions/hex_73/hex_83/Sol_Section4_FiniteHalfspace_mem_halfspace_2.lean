-- Prove2me | solution 2 for Section4.FiniteHalfspace.mem_halfspace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:02.956878+00:00
-- url     : https://prove2.me/submissions/6e0c5ca5-78ba-460f-bebb-8c3a172db289

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem solution {e : ℕ → ℝ} {b : ℕ → V →L[ℝ] ℝ} {n : ℕ} {v : V} :
    v ∈ halfspace e b n ↔ 0 ≤ e n + b n v := by 
  exact Iff.rfl
