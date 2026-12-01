-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.two_apex_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:25:03.887806+00:00
-- url     : https://prove2.me/submissions/c3faa945-f80b-4200-baf9-e1d0b2ac560a

module
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_22.hex_be.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DoubleCount
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
public import Theorems.hex_c8.hex_12.Thm_LeanPool_DrossFractionalTriangleDecomposition_card4_pairwise
public import Theorems.hex_8c.hex_09.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4pair_iff_clique
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (e e' : Sym2 V) :
    ((G.cliqueFinset 3).filter (fun t =>
      K4pair G e e' ∧ e ∈ triEdges t ∧
        ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e)).card =
      if K4pair G e e' then 2 else 0 := by
  induction e using Sym2.inductionOn with | _ a b =>
  induction e' using Sym2.inductionOn with | _ x y =>
  by_cases hk : K4pair G (s(a,b)) (s(x,y))
  · have hcl := (k4pair_iff_clique G a b x y).mp hk
    have hd := card4_pairwise hcl.card_eq
    rw [if_pos hk]
    have heq :
        (G.cliqueFinset 3).filter (fun t =>
          K4pair G (s(a,b)) (s(x,y)) ∧ s(a,b) ∈ triEdges t ∧
            ∃ v, v ∈ t ∧ v ∈ s(x,y) ∧ v ∉ s(a,b)) =
          {{a,b,x}, {a,b,y}} := by
      ext t
      simp only [Finset.mem_filter, hk, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hedge, v, hvt, hvxy, hvab⟩
        have habt : a ∈ t ∧ b ∈ t := by
          exact (show (a ∈ t ∧ b ∈ t) ∧ ¬s(a,b).IsDiag from
            (by simpa only [triEdges, Finset.mem_filter, Finset.mk_mem_sym2_iff] using hedge)).1
        have hv : v = x ∨ v = y := by simpa only [Sym2.mem_iff] using hvxy
        rcases hv with hv | hv
        · subst v
          left
          symm
          apply Finset.eq_of_subset_of_card_le
          · exact fun z hz => by
              rcases (show z = a ∨ z = b ∨ z = x by simpa using hz) with hza | hzb | hzx
              · simpa [hza] using habt.1
              · simpa [hzb] using habt.2
              · simpa [hzx] using hvt
          · rw [((SimpleGraph.mem_cliqueFinset_iff).mp ht).card_eq]
            simp [hd.1, hd.2.1, hd.2.2.2.1]
        · subst v
          right
          symm
          apply Finset.eq_of_subset_of_card_le
          · exact fun z hz => by
              rcases (show z = a ∨ z = b ∨ z = y by simpa using hz) with hza | hzb | hzy
              · simpa [hza] using habt.1
              · simpa [hzb] using habt.2
              · simpa [hzy] using hvt
          · rw [((SimpleGraph.mem_cliqueFinset_iff).mp ht).card_eq]
            simp [hd.1, hd.2.2.1, hd.2.2.2.2.1]
      · intro ht
        rcases ht with rfl | rfl
        · refine ⟨?_, ?_, x, by simp, by simp, ?_⟩
          · rw [SimpleGraph.mem_cliqueFinset_iff]
            apply is3Clique_iff.mpr
            exact ⟨a, b, x,
              hcl.1 (by simp) (by simp) hd.1,
              hcl.1 (by simp) (by simp) hd.2.1,
              hcl.1 (by simp) (by simp) hd.2.2.2.1, rfl⟩
          · simp only [triEdges, Finset.mem_filter, Finset.mk_mem_sym2_iff]
            exact ⟨⟨by simp, by simp⟩, by simpa [Sym2.mk_isDiag_iff] using hd.1⟩
          · simpa only [Sym2.mem_iff, not_or] using ⟨hd.2.1.symm, hd.2.2.2.1.symm⟩
        · refine ⟨?_, ?_, y, by simp, by simp, ?_⟩
          · rw [SimpleGraph.mem_cliqueFinset_iff]
            apply is3Clique_iff.mpr
            exact ⟨a, b, y,
              hcl.1 (by simp) (by simp) hd.1,
              hcl.1 (by simp) (by simp) hd.2.2.1,
              hcl.1 (by simp) (by simp) hd.2.2.2.2.1, rfl⟩
          · simp only [triEdges, Finset.mem_filter, Finset.mk_mem_sym2_iff]
            exact ⟨⟨by simp, by simp⟩, by simpa [Sym2.mk_isDiag_iff] using hd.1⟩
          · simpa only [Sym2.mem_iff, not_or] using ⟨hd.2.2.1.symm, hd.2.2.2.2.1.symm⟩
    rw [heq]
    rw [Finset.card_pair]
    have hne : ({a,b,x} : Finset V) ≠ {a,b,y} := by
      intro hxy
      have hy : y ∈ ({a,b,x} : Finset V) := hxy ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hya | hyb | hyx
      · exact hd.2.2.1 hya.symm
      · exact hd.2.2.2.2.1 hyb.symm
      · exact hd.2.2.2.2.2 hyx.symm
    exact hne
  · rw [if_neg hk]
    simp [hk]
end LeanPool.DrossFractionalTriangleDecomposition
