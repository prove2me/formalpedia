-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.codeg_ge_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:27:36.398506+00:00
-- url     : https://prove2.me/submissions/ac928bec-d251-4296-9d12-c2f630d657d0

module
public import Definitions.hex_74.hex_4e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutPartnerCount
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_d1.hex_2c.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutDensity
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree) (u v : V) :
    8 * Fintype.card V ≤ 10 * codeg G u v := by
  have hdu : 9 * Fintype.card V ≤ 10 * G.degree u :=
    le_trans h (by simpa using Nat.mul_le_mul_left 10 (G.minDegree_le_degree u))
  have hdv : 9 * Fintype.card V ≤ 10 * G.degree v :=
    le_trans h (by simpa using Nat.mul_le_mul_left 10 (G.minDegree_le_degree v))
  have hun : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ Fintype.card V :=
    le_trans (Finset.card_le_univ _) (le_of_eq Finset.card_univ)
  have hsum := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hsum
  rw [codeg]
  omega
end LeanPool.DrossFractionalTriangleDecomposition
