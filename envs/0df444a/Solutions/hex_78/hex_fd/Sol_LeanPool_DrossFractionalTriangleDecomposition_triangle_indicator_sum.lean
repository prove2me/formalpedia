-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.triangle_indicator_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:32:34.226847+00:00
-- url     : https://prove2.me/submissions/580a2b96-77c6-4e58-a0ea-30ee2d16b65e

module
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Mathlib.Tactic.NormNum
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (e : Sym2 V) :
    (∑ t ∈ G.cliqueFinset 3,
      if e ∈ triEdges t then (if t = {u, v, w} then (1 : ℝ) else 0) else 0) =
      if e ∈ triEdges {u, v, w} then 1 else 0 := by
  have hT : {u, v, w} ∈ G.cliqueFinset 3 :=
    mem_cliqueFinset_iff.mpr (is3Clique_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩)
  rw [sum_eq_single {u, v, w}]
  · simp
  · intro t ht hne
    simp [hne]
  · intro hnot
    exact (hnot hT).elim
end LeanPool.DrossFractionalTriangleDecomposition
