-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.peeled_heavy_triangle_degree_add_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:32:26.707834+00:00
-- url     : https://prove2.me/submissions/6ea67e46-0ea4-49e4-8f9b-18a6ca7c591e

module
public import Definitions.hex_23.hex_c4.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingGeometry
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x : V} :
    G.degree x ≤ (G.deleteEdges (triEdges {u, v, w})).degree x + 2 := by
  rw [← G.card_neighborFinset_eq_degree, ← (G.deleteEdges _).card_neighborFinset_eq_degree]
  let A := (G.deleteEdges (triEdges {u, v, w})).neighborFinset x
  let B := G.neighborFinset x
  have hAB : A ⊆ B := by
    intro y hy
    simp only [B, G.mem_neighborFinset]
    change y ∈ (G.deleteEdges (triEdges {u, v, w})).neighborFinset x at hy
    exact (deleteEdges_adj.mp ((G.deleteEdges _).mem_neighborFinset x y |>.mp hy)).1
  have hBA : B \ A ⊆ ({u, v, w} : Finset V) := by
    intro y hy
    have hyadj : G.Adj x y := (G.mem_neighborFinset x y).mp (mem_sdiff.mp hy).1
    simp only [mem_insert, mem_singleton]
    by_contra hn
    have hnot : s(x, y) ∉ triEdges {u, v, w} := by
      intro he
      have hall := (mem_sym2_iff.mp (mem_filter.mp he).1) y (by simp)
      exact hn (by simpa using hall)
    apply (mem_sdiff.mp hy).2
    simp [A, (G.deleteEdges _).mem_neighborFinset, deleteEdges_adj, hyadj, hnot]
  have hcard : #(B \ A) ≤ 2 := by
    by_cases hempty : B \ A = ∅
    · simp [hempty]
    · obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hempty
      have hxmem : x ∈ ({u, v, w} : Finset V) := by
        have hyadj : G.Adj x y := (G.mem_neighborFinset x y).mp (mem_sdiff.mp hy).1
        by_contra hx
        have hnot : s(x, y) ∉ triEdges {u, v, w} := by
          intro he
          have hall := (mem_sym2_iff.mp (mem_filter.mp he).1) x (by simp)
          exact hx (by simpa using hall)
        apply (mem_sdiff.mp hy).2
        simp [A, (G.deleteEdges _).mem_neighborFinset, deleteEdges_adj, hyadj, hnot]
      have hsub : B \ A ⊆ ({u, v, w} : Finset V).erase x := by
        intro z hz
        refine mem_erase.mpr ⟨?_, hBA hz⟩
        exact ((G.mem_neighborFinset x z).mp (mem_sdiff.mp hz).1).ne.symm
      have hc := card_le_card hsub
      have hthree : #({u, v, w} : Finset V) ≤ 3 := by
        calc
          #({u, v, w} : Finset V) ≤ #({v, w} : Finset V) + 1 := card_insert_le _ _
          _ ≤ (#{w} + 1) + 1 := by gcongr; exact card_insert_le _ _
          _ ≤ 3 := by simp
      have herase : #(({u, v, w} : Finset V).erase x) + 1 = #({u, v, w} : Finset V) :=
        card_erase_add_one hxmem
      omega
  rw [← card_sdiff_add_card_inter B A, inter_eq_right.mpr hAB]
  change #(B \ A) + #A ≤ #A + 2
  omega
end LeanPool.DrossFractionalTriangleDecomposition
