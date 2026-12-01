-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.triEdges_heavy_triangle_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:31:55.193118+00:00
-- url     : https://prove2.me/submissions/024d2b1f-d94b-49ae-8933-2f4538e8b9a9

module
public import Definitions.hex_fe.hex_a5.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_NoHeavyTriangle
public import Aesop
public import Definitions.hex_23.hex_c4.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingGeometry
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*}
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    triEdges {u, v, w} ⊆ G.edgeFinset := by
  simp only [subset_iff, Sym2.forall, triEdges, mem_filter, mem_sym2_iff,
    mem_insert, mem_singleton, mem_edgeFinset]
  rintro a b ⟨hab, hdiag⟩
  have ha : a = u ∨ a = v ∨ a = w := hab a (by simp)
  have hb : b = u ∨ b = v ∨ b = w := hab b (by simp)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp_all [SimpleGraph.mem_edgeSet, G.adj_comm]
end LeanPool.DrossFractionalTriangleDecomposition
