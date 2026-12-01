-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.triThrough_of_minDegree_eq_card_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:31:31.452157+00:00
-- url     : https://prove2.me/submissions/969fb166-f63a-4a80-8a11-c2682ff57e5c

module
public import Definitions.hex_2d.hex_71.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase
public import Definitions.hex_e8.hex_17.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CompleteCase
public import Theorems.hex_0e.hex_00.Thm_LeanPool_DrossFractionalTriangleDecomposition_adj_of_minDegree_eq_card_sub_one
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
public import Theorems.hex_70.hex_d1.Thm_LeanPool_DrossFractionalTriangleDecomposition_triThrough_edge
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj]
    (hmin : G.minDegree = Fintype.card V - 1)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    triThrough G e = Fintype.card V - 2 := by
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : G.Adj u v := he
    rw [triThrough_edge G huv, codeg]
    have hnei (x : V) : G.neighborFinset x = Finset.univ \ {x} := by
      ext w
      simp only [mem_neighborFinset, mem_sdiff, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => h.ne.symm,
        fun h => adj_of_minDegree_eq_card_sub_one G hmin (Ne.symm h)⟩
    rw [hnei u, hnei v]
    have hset : (Finset.univ \ {u}) ∩ (Finset.univ \ {v}) =
        Finset.univ \ ({u, v} : Finset V) := by
      ext w
      simp only [mem_inter, mem_sdiff, mem_univ, true_and,
        mem_singleton, mem_insert]
      tauto
    rw [hset, card_sdiff]
    simp [Finset.card_pair huv.ne]
end LeanPool.DrossFractionalTriangleDecomposition
