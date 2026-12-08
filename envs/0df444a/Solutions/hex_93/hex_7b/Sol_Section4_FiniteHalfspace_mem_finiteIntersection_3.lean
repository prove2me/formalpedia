-- Prove2me | solution 3 for Section4.FiniteHalfspace.mem_finiteIntersection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:05:34.635486+00:00
-- url     : https://prove2.me/submissions/7ce517ad-1f30-423d-893c-3ff390c7343b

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold finiteIntersection; first | tauto | simp_all | grind | aesop)
