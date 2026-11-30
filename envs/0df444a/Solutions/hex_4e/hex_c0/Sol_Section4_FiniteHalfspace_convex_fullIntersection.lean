-- Prove2me | solution 1 for Section4.FiniteHalfspace.convex_fullIntersection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:15.602897+00:00
-- url     : https://prove2.me/submissions/6b09367e-96ea-4207-b5c9-f7d0dfe6797b

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
import Theorems.hex_09.hex_f2.Thm_Section4_FiniteHalfspace_convex_halfspace
attribute [local simp] Section4.FiniteHalfspace.mem_halfspace
attribute [local simp] Section4.FiniteHalfspace.mem_finiteIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_fullIntersection

set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Section4.FiniteHalfspace
theorem _root_.solution (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ) :
    Convex ℝ (fullIntersection e b) := by
  rw [show fullIntersection e b = ⋂ n, halfspace e b n by
    ext v
    simp [fullIntersection]]
  exact convex_iInter fun n ↦ convex_halfspace e b n
end Section4.FiniteHalfspace
