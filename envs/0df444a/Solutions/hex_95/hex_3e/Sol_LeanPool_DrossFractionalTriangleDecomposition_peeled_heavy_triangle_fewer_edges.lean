-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.peeled_heavy_triangle_fewer_edges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:33:07.992785+00:00
-- url     : https://prove2.me/submissions/62898cea-531e-445f-bb38-2a2579720b19

module
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Mathlib.Tactic.NormNum
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
public import Theorems.hex_0d.hex_86.Thm_LeanPool_DrossFractionalTriangleDecomposition_triEdges_heavy_triangle_card
public import Theorems.hex_bd.hex_95.Thm_LeanPool_DrossFractionalTriangleDecomposition_triEdges_heavy_triangle_subset


set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    (G.deleteEdges (triEdges {u, v, w})).edgeFinset.card < G.edgeFinset.card := by
  have hsub := triEdges_heavy_triangle_subset G huv huw hvw
  have hcard := triEdges_heavy_triangle_card G huv huw hvw
  rw [edgeFinset_deleteEdges, card_sdiff_of_subset hsub]
  apply Nat.sub_lt
  · have hc := card_le_card hsub
    omega
  · omega
end LeanPool.DrossFractionalTriangleDecomposition
