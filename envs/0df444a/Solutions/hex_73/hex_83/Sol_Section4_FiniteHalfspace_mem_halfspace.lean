-- Prove2me | solution 1 for Section4.FiniteHalfspace.mem_halfspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:13.054596+00:00
-- url     : https://prove2.me/submissions/0f10807b-247c-44e7-a221-f1e48a640f55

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
namespace Section4.FiniteHalfspace
theorem _root_.solution {e : ℕ → ℝ} {b : ℕ → V →L[ℝ] ℝ} {n : ℕ} {v : V} :
    v ∈ halfspace e b n ↔ 0 ≤ e n + b n v :=
  Iff.rfl
end Section4.FiniteHalfspace
