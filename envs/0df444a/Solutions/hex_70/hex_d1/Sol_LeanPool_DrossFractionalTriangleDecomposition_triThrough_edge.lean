-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.triThrough_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:26:47.646191+00:00
-- url     : https://prove2.me/submissions/f7fe1b14-ee55-41dc-b33f-f4461f45efea

module
public import Definitions.hex_6b.hex_62.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Coverage
public import Definitions.hex_ee.hex_eb.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_K4Counting
public import Definitions.hex_76.hex_98.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutBridges
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    triThrough G (s(u, v)) = codeg G u v := by
  rw [triThrough, codeg]
  symm
  have hnuv : u ≠ v := huv.ne
  apply Finset.card_bij (fun w _ => ({u, v, w} : Finset V))
  · -- maps into the triangle set
    intro w hw
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
    obtain ⟨hwu, hwv⟩ := hw
    rw [Finset.mem_filter, mem_cliqueFinset_iff]
    refine ⟨is3Clique_iff.2 ⟨u, v, w, huv, hwu, hwv, rfl⟩, ?_⟩
    simp only [triEdges, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
    exact ⟨⟨by simp, by simp⟩, hnuv⟩
  · -- injective
    intro w1 hw1 w2 hw2 heq
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw1 hw2
    have h1 : w1 ∈ ({u, v, w2} : Finset V) := heq ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h | h
    · exact absurd h.symm hw1.1.ne
    · exact absurd h.symm hw1.2.ne
    · exact h
  · -- surjective
    intro t ht
    rw [Finset.mem_filter, mem_cliqueFinset_iff] at ht
    obtain ⟨hclique, hedge⟩ := ht
    simp only [triEdges, Finset.mem_filter, Finset.mk_mem_sym2_iff] at hedge
    obtain ⟨⟨hut, hvt⟩, _⟩ := hedge
    have hsub : ({u, v} : Finset V) ⊆ t := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc2 : ({u, v} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hnuv]), Finset.card_singleton]
    have hc1 : (t \ ({u, v} : Finset V)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hclique.card_eq, hc2]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
    have hwt : w ∈ t := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1
    have hwnuv : w ∉ ({u, v} : Finset V) :=
      (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).2
    have hwu : w ≠ u := fun h => hwnuv (by simp [h])
    have hwv : w ≠ v := fun h => hwnuv (by simp [h])
    refine ⟨w, ?_, ?_⟩
    · rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
      exact ⟨(hclique.1 hut hwt (Ne.symm hwu)), (hclique.1 hvt hwt (Ne.symm hwv))⟩
    · -- {u,v,w} = t
      have : t = insert u (insert v {w}) := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          by_cases hxuv : x ∈ ({u, v} : Finset V)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv ⊢; tauto
          · have : x ∈ t \ ({u, v} : Finset V) := Finset.mem_sdiff.mpr ⟨hx, hxuv⟩
            rw [hw, Finset.mem_singleton] at this; simp [this]
        · rw [hclique.card_eq]
          have e1 := Finset.card_insert_le u (insert v {w} : Finset V)
          have e2 := Finset.card_insert_le v ({w} : Finset V)
          simp only [Finset.card_singleton] at e2
          omega
      exact this.symm
end LeanPool.DrossFractionalTriangleDecomposition
