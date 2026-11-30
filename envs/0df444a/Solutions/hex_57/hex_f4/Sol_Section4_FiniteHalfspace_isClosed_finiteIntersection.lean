-- Prove2me | solution 1 for Section4.FiniteHalfspace.isClosed_finiteIntersection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:04.752056+00:00
-- url     : https://prove2.me/submissions/17c421c2-6db2-4e29-8971-58a8a8c9e7d3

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
import Theorems.hex_2f.hex_bb.Thm_Section4_FiniteHalfspace_isClosed_halfspace
attribute [local simp] Section4.FiniteHalfspace.mem_halfspace
attribute [local simp] Section4.FiniteHalfspace.mem_finiteIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_fullIntersection

set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Section4.FiniteHalfspace
theorem _root_.solution (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (I : Finset ℕ) :
    IsClosed (finiteIntersection e b I) := by
  rw [show finiteIntersection e b I = ⋂ n : {n // n ∈ I}, halfspace e b n by
    ext v
    simp [finiteIntersection]]
  exact isClosed_iInter fun n ↦ isClosed_halfspace e b n
end Section4.FiniteHalfspace
