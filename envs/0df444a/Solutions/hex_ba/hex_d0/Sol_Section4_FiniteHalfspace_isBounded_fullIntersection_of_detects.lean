-- Prove2me | solution 1 for Section4.FiniteHalfspace.isBounded_fullIntersection_of_detects
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:49.522797+00:00
-- url     : https://prove2.me/submissions/a44556a5-3040-4917-a5db-da40bb92e3c3

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Theorems.hex_49.hex_12.Thm_Section4_FiniteHalfspace_fullIntersection_subset_finiteIntersection
import Theorems.hex_6f.hex_37.Thm_Section4_FiniteHalfspace_exists_bounded_finiteIntersection

set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Section4.FiniteHalfspace
theorem _root_.solution [FiniteDimensional ℝ V]
    (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (hdetect : ∀ v : V, v ≠ 0 → ∃ n, b n v < 0) :
    Bornology.IsBounded (fullIntersection e b) := by
  obtain ⟨I, hI⟩ := exists_bounded_finiteIntersection e b hdetect
  exact hI.subset (fullIntersection_subset_finiteIntersection e b I)
end Section4.FiniteHalfspace
