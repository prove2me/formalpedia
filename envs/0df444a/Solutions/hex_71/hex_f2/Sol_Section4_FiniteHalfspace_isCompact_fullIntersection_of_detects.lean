-- Prove2me | solution 1 for Section4.FiniteHalfspace.isCompact_fullIntersection_of_detects
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:51:13.859842+00:00
-- url     : https://prove2.me/submissions/d2e15e5a-2069-4981-a688-73c7a0d9bc18

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Theorems.hex_18.hex_20.Thm_Section4_FiniteHalfspace_isClosed_fullIntersection
import Theorems.hex_ba.hex_d0.Thm_Section4_FiniteHalfspace_isBounded_fullIntersection_of_detects

set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Section4.FiniteHalfspace
theorem _root_.solution [FiniteDimensional ℝ V]
    (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (hdetect : ∀ v : V, v ≠ 0 → ∃ n, b n v < 0) :
    IsCompact (fullIntersection e b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_fullIntersection e b)
    (isBounded_fullIntersection_of_detects e b hdetect)
end Section4.FiniteHalfspace
