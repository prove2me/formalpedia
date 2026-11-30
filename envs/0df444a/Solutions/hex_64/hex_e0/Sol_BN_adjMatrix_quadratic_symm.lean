-- Prove2me | solution 1 for BN.adjMatrix_quadratic_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:24.580771+00:00
-- url     : https://prove2.me/submissions/b4ac5ef0-3df3-4475-8239-0fa3ea4c74c4

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V]
namespace BN
theorem _root_.solution (y d : V → ℝ) :
    y ⬝ᵥ G.adjMatrix ℝ *ᵥ d = d ⬝ᵥ G.adjMatrix ℝ *ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, G.transpose_adjMatrix, dotProduct_comm]
end BN
