-- Prove2me | solution 1 for BN.adjMatrix_dotProduct_e_sub_e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:24.027506+00:00
-- url     : https://prove2.me/submissions/a852c85c-3622-4672-ab0a-51573b763f08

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
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BN
theorem _root_.solution (y : V → ℝ) {i j : V} :
    (e i - e j) ⬝ᵥ G.adjMatrix ℝ *ᵥ y =
      (G.adjMatrix ℝ *ᵥ y) i - (G.adjMatrix ℝ *ᵥ y) j := by
  rw [sub_dotProduct]
  simp only [e, single_dotProduct, one_mul]
end BN
