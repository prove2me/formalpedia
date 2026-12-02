-- Prove2me | solution 1 for IncApproxVC.Oblivious.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:58:50.484814+00:00
-- url     : https://prove2.me/submissions/4f51cb03-0473-452a-a387-56c700517b06

import Definitions.hex_e1.hex_55.Def_IncApproxVC_Oblivious_Digraph
import Definitions.hex_eb.hex_a8.Def_IncApproxVC_Oblivious_Cuts
import Definitions.hex_b0.hex_89.Def_IncApproxVC_Oblivious_Flow

section
set_option autoImplicit false

namespace IncApproxVC.Oblivious.Dev.L51

open IncApproxVC.Oblivious

theorem capOut_eq {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    (u : V × V → ℝ) (α : ℝ) (S : Finset (Option V)) (ht : none ∉ S) :
    (G.alphaNet u α).capOut S =
      G.capOutG u (Finset.univ.filter fun v => some v ∈ S) +
        α * (G.vol (Finset.univ.filter fun v => some v ∈ S) : ℝ) := by
  classical
  unfold FlowNet.capOut
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold Digraph.capOutG Digraph.outBoundary Digraph.edgesBetween
    rw [Finset.sum_filter, ← Finset.sum_coe_sort G.edges]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Digraph.alphaNet]
    exact if_congr (by simp) rfl rfl
  · unfold Digraph.vol
    push_cast
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : some v ∈ S <;> simp [Digraph.alphaNet, h, ht]

theorem vol_univ {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (hG : G.Loopless) :
    G.vol Finset.univ = G.numEdges := by
  unfold Digraph.vol Digraph.numEdges
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold Digraph.outDeg Digraph.outBoundary Digraph.edgesBetween
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_compl]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun h3 => hG e h1 (h2.trans h3.symm)⟩

end IncApproxVC.Oblivious.Dev.L51

namespace IncApproxVC.Oblivious

open Dev.L51 in
theorem chk_lemma_5_1 {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (hG : G.Loopless)
    (u : V × V → ℝ) (hu : ∀ e ∈ G.edges, 0 < u e) (α : ℝ) (hα : 0 < α) (s : V)
    (S : Finset (Option V)) (hs : some s ∈ S) (ht : none ∉ S) (F : ℝ)
    (hF : (G.alphaNet u α).capOut S = F) :
    G.capOutG u (Finset.univ.filter fun v => some v ∈ S) +
        α * (G.vol (Finset.univ.filter fun v => some v ∈ S) : ℝ) = F ∧
      (F / α < (G.numEdges : ℝ) →
        s ∈ (Finset.univ.filter fun v => some v ∈ S) ∧
          Digraph.IsEdgeCut (Finset.univ.filter fun v => some v ∈ S)
            (Finset.univ.filter fun v => some v ∈ S)ᶜ) := by
  have h1 := capOut_eq G u α S ht
  rw [hF] at h1
  refine ⟨h1.symm, fun hlt => ⟨by simp [hs], ?_⟩⟩
  refine ⟨by ext x; by_cases h : some x ∈ S <;> simp [h], disjoint_compl_right, ⟨s, by simp [hs]⟩, ?_⟩
  rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
  intro hall
  rw [hall] at h1
  have hb : G.outBoundary Finset.univ = ∅ := by
    unfold Digraph.outBoundary Digraph.edgesBetween
    simp
  have hc : G.capOutG u Finset.univ = 0 := by
    unfold Digraph.capOutG; rw [hb]; simp
  rw [hc, vol_univ G hG] at h1
  have : F / α = G.numEdges := by rw [h1]; field_simp; ring
  linarith

end IncApproxVC.Oblivious
end

theorem solution : type_of% @IncApproxVC.Oblivious.chk_lemma_5_1 := @IncApproxVC.Oblivious.chk_lemma_5_1
