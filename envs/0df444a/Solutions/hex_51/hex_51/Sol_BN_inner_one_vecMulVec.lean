-- Prove2me | solution 1 for BN.inner_one_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:45:16.04028+00:00
-- url     : https://prove2.me/submissions/6698e072-3887-498a-bad5-7233bf98fcbe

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
import Theorems.hex_15.hex_3d.Thm_BN_inner_eq_sum
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V]
namespace BN
theorem _root_.solution (p : V → ℝ) :
    inner (of fun _ _ => (1 : ℝ)) (vecMulVec p p) = (∑ i, p i) ^ 2 := by
  rw [inner_eq_sum]
  simp only [of_apply, vecMulVec_apply]
  simp_rw [one_mul]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, pow_two]
end BN
