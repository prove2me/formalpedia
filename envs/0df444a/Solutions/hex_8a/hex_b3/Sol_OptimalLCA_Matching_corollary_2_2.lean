-- Prove2me | solution 1 for OptimalLCA.Matching.corollary_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T17:00:17.523148+00:00
-- url     : https://prove2.me/submissions/25272a3e-e57a-45ae-948c-1a6845d589ac

import Definitions.hex_7d.hex_e7.Def_MatousekLP_Integrality_BipartiteGraph
import Definitions.hex_6c.hex_e2.Def_OptimalLCA_Matching_Graph
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Theorems.hex_d6.hex_91.Thm_MatousekLP_Integrality_konig

namespace OptimalLCA.Matching

/-- Corollary 2.2. On a bipartite graph every fractional matching has value at most
`ν(G)`; hence `ν_f(G) = ν(G)`. -/
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : MatousekLP.Integrality.IsBipartite G) :
    (∀ f : Sym2 V → ℝ, IsFracMatching G f → fracValue G f ≤ (matchingNumber G : ℝ)) ∧
      fracMatchingNumber G = (matchingNumber G : ℝ) := by
  classical
  obtain ⟨M, hM, hmax, C, hC, _, hMC⟩ := MatousekLP.Integrality.konig G hG
  have hmSub : M ⊆ G.edgeFinset := fun e he => SimpleGraph.mem_edgeFinset.mpr (hM.1 e he)
  have hN : matchingNumber G = M.card := by
    unfold matchingNumber
    apply le_antisymm
    · apply Finset.sup_le
      intro K hK
      exact hmax K (Finset.mem_filter.mp hK).2
    · apply Finset.le_sup
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hmSub,hM⟩
  have hCover (e : Sym2 V) (he : e ∈ G.edgeFinset) : ∃ v ∈ C, v ∈ e := by
    induction e using Sym2.inductionOn with
    | hf a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      rcases hC hab with ha | hb
      · exact ⟨a,ha,Sym2.mem_mk_left _ _⟩
      · exact ⟨b,hb,Sym2.mem_mk_right _ _⟩
  have hUpper (f : Sym2 V → ℝ) (hf : IsFracMatching G f) : fracValue G f ≤ (C.card : ℝ) := by
    unfold fracValue
    calc
      (∑ e ∈ G.edgeFinset, f e) ≤
          ∑ e ∈ G.edgeFinset, ∑ v ∈ C, if v ∈ e then f e else 0 := by
        apply Finset.sum_le_sum
        intro e he
        obtain ⟨v,hv,hve⟩ := hCover e he
        have hn (x : V) (_ : x ∈ C) : 0 ≤ (if x ∈ e then f e else 0) := by
          split <;> simp [hf.1 e he]
        simpa [hve] using Finset.single_le_sum hn hv
      _ = ∑ v ∈ C, ∑ e ∈ G.edgeFinset.filter (fun e => v ∈ e), f e := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
      _ ≤ ∑ v ∈ C, (1 : ℝ) := Finset.sum_le_sum (fun v _ => hf.2 v)
      _ = _ := by simp
  let w (e : Sym2 V) : ℝ := if e ∈ M then 1 else 0
  have hw : IsFracMatching G w := by
    refine ⟨fun e _ => by dsimp [w]; split <;> norm_num, ?_⟩
    intro v
    have hh : (G.edgeFinset.filter (fun e => v ∈ e)).filter (fun e => e ∈ M) =
        M.filter (fun e => v ∈ e) := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hmSub h.1,h.2⟩,h.1⟩⟩
    unfold w
    rw [← Finset.sum_filter, hh]
    simp only [Finset.sum_const,nsmul_one]
    exact_mod_cast hM.2 v
  have hwValue : fracValue G w = (M.card : ℝ) := by
    have hh : G.edgeFinset.filter (fun e => e ∈ M) = M := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨hmSub h,h⟩⟩
    unfold fracValue w
    rw [← Finset.sum_filter,hh]
    simp
  rw [hN, hMC]
  refine ⟨hUpper, ?_⟩
  let values : Set ℝ := {r | ∃ f, IsFracMatching G f ∧ fracValue G f = r}
  have hmem : (C.card : ℝ) ∈ values := ⟨w,hw,by simpa only [hMC] using hwValue⟩
  have hbound (x : ℝ) (hx : x ∈ values) : x ≤ (C.card : ℝ) := by
    obtain ⟨f,hf,rfl⟩ := hx
    exact hUpper f hf
  exact le_antisymm (csSup_le ⟨_,hmem⟩ hbound) (le_csSup ⟨_,hbound⟩ hmem)


end OptimalLCA.Matching
