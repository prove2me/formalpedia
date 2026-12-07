-- Prove2me | solution 2 for Section4.FiniteHalfspace.mem_finiteIntersection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:48:32.465812+00:00
-- url     : https://prove2.me/submissions/84eafc7a-3af2-4150-aa16-9dd82cb0c6df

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
theorem solution {e : ℕ → ℝ} {b : ℕ → V →L[ℝ] ℝ}
    {I : Finset ℕ} {v : V} :
    v ∈ finiteIntersection e b I ↔ ∀ n ∈ I, v ∈ halfspace e b n := by 
  exact Iff.rfl
