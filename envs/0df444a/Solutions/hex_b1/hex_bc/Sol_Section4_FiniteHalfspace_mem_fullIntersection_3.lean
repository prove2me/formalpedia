-- Prove2me | solution 3 for Section4.FiniteHalfspace.mem_fullIntersection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:00:21.618154+00:00
-- url     : https://prove2.me/submissions/7e3fa666-f109-4545-9c9f-60c8251ad0b6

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
theorem solution {e : ℕ → ℝ} {b : ℕ → V →L[ℝ] ℝ} {v : V} :
    v ∈ fullIntersection e b ↔ ∀ n, v ∈ halfspace e b n := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold fullIntersection; first | tauto | simp_all | grind | aesop)
