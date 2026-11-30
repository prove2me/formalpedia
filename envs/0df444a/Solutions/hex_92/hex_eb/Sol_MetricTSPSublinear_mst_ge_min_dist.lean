-- Prove2me | solution 1 for MetricTSPSublinear.mst_ge_min_dist
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:50:13.452583+00:00
-- url     : https://prove2.me/submissions/affde28c-d81d-42a9-81e9-60dc8f5f0743

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card

open CombOpt.SpanningTree

namespace MstMinAux

def wappend {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (wappend p q)

theorem wappend_edges {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → (p : G.Walk u v) →
    (q : G.Walk v w) → (wappend p q).edges = p.edges ++ q.edges
  | _, _, _, .nil _, q => rfl
  | _, _, _, .cons e h p, q => by
    show e :: (wappend p q).edges = e :: (p.edges ++ q.edges)
    rw [wappend_edges p q]

theorem walk_map {m n : ℕ} (ι : Fin m → Fin n) (T : Finset (Sym2 (Fin m))) :
    {a b : Fin m} → (p : (DoublingMST.completeGraph m).Walk a b) → (∀ e ∈ p.edges, e ∈ T) →
      ∃ q : (DoublingMST.completeGraph n).Walk (ι a) (ι b), ∀ e ∈ q.edges, e ∈ T.image (Sym2.map ι)
  | _, _, .nil _, _ => ⟨.nil _, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
  | _, _, .cons (u := u) (v := v) e h p, hp => by
    obtain ⟨q, hq⟩ := walk_map ι T p (fun e' he' => hp e' (by
      simp [CombOpt.SpanningTree.Graph.Walk.edges, he']))
    have he : e = s(u, v) := h
    refine ⟨.cons (Sym2.map ι e) (by show Sym2.map ι e = s(ι u, ι v); rw [he]; rfl) q, ?_⟩
    intro e' he'
    simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he'
    rcases he' with rfl | h'
    · exact Finset.mem_image_of_mem _ (hp e (by simp [CombOpt.SpanningTree.Graph.Walk.edges]))
    · exact hq e' h'

theorem exists_tree (m : ℕ) (hm : 1 ≤ m) :
    ∃ T : Finset (Sym2 (Fin m)), (DoublingMST.completeGraph m).IsSpanningTree T := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set T : Finset (Sym2 (Fin (k + 1))) := Finset.univ.image (fun i : Fin k => s(i.castSucc, i.succ))
    with hT
  have hmemT : ∀ i : Fin k, s(i.castSucc, i.succ) ∈ T :=
    fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hfrom0 : ∀ v : Fin (k + 1), ∃ q : (DoublingMST.completeGraph (k + 1)).Walk 0 v,
      ∀ e ∈ q.edges, e ∈ T := by
    intro v
    induction v using Fin.induction with
    | zero => exact ⟨CombOpt.SpanningTree.Graph.Walk.nil 0, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    | succ j ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨wappend q (CombOpt.SpanningTree.Graph.Walk.cons (G := DoublingMST.completeGraph (k + 1))
        s(j.castSucc, j.succ) rfl (CombOpt.SpanningTree.Graph.Walk.nil _)), ?_⟩
      intro e he
      rw [wappend_edges] at he
      rcases List.mem_append.mp he with h | h
      · exact hq e h
      · simp [CombOpt.SpanningTree.Graph.Walk.edges] at h; rw [h]; exact hmemT j
  have hto0 : ∀ v : Fin (k + 1), ∃ q : (DoublingMST.completeGraph (k + 1)).Walk v 0,
      ∀ e ∈ q.edges, e ∈ T := by
    intro v
    induction v using Fin.induction with
    | zero => exact ⟨CombOpt.SpanningTree.Graph.Walk.nil 0, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    | succ j ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨CombOpt.SpanningTree.Graph.Walk.cons s(j.castSucc, j.succ) Sym2.eq_swap q, ?_⟩
      intro e he
      simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he
      rcases he with h | h
      · rw [h]; exact hmemT j
      · exact hq e h
  have hconn : (DoublingMST.completeGraph (k + 1)).SpanConnected T := by
    intro u v
    obtain ⟨q1, hq1⟩ := hto0 u
    obtain ⟨q2, hq2⟩ := hfrom0 v
    refine ⟨wappend q1 q2, fun e he => ?_⟩
    rw [wappend_edges] at he
    rcases List.mem_append.mp he with h | h
    · exact hq1 e h
    · exact hq2 e h
  have hTcard : (T.card : ℤ) = Fintype.card (Fin (k + 1)) - 1 := by
    rw [hT, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    · push_cast; ring
    · intro i j hij
      simp only at hij
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective k h1
      · have := congrArg Fin.val h1
        have := congrArg Fin.val h2
        simp at *; omega
  exact ⟨T, (isSpanningTree_iff_card _ T hconn).mpr hTcard⟩

end MstMinAux

open MstMinAux in
theorem solution {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (δ : ℝ) (hδ : ∀ u v, u ≠ v → δ ≤ d u v) :
    ((n : ℝ) - 1) * δ ≤ DoublingMST.mstWeight d := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨T0, hT0⟩ := exists_tree n hn
  unfold DoublingMST.mstWeight
  refine le_csInf ⟨_, T0, hT0, rfl⟩ ?_
  rintro w ⟨T, hT, rfl⟩
  have hnoloop : ∀ e ∈ T, ¬ e.IsDiag := by
    intro e he hdiag
    induction e with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hdiag
      subst hdiag
      apply hT.2
      refine ⟨a, .cons s(a, a) rfl (.nil _), ⟨?_, ?_, ?_⟩, ?_⟩
      · simp [CombOpt.SpanningTree.Graph.Walk.edges]
      · simp [CombOpt.SpanningTree.Graph.Walk.support]
      · simp [CombOpt.SpanningTree.Graph.Walk.edges]
      · intro e' he'
        simp [CombOpt.SpanningTree.Graph.Walk.edges] at he'
        rw [he']; exact he
  have hTcard := (isSpanningTree_iff_card _ T hT.1).mp hT
  rw [Fintype.card_fin] at hTcard
  have hTcardR : (T.card : ℝ) = (n : ℝ) - 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) hTcard; push_cast at this; exact this
  have hedge : ∀ e ∈ T, δ ≤ DoublingMST.edgeCost d e := by
    intro e he
    have hnd := hnoloop e he
    induction e with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hnd
      show δ ≤ min (d a b) (d b a)
      exact le_min (hδ a b hnd) (hδ b a (Ne.symm hnd))
  unfold DoublingMST.treeWeight
  calc ((n : ℝ) - 1) * δ = ∑ e ∈ T, δ := by rw [Finset.sum_const, nsmul_eq_mul, hTcardR]
    _ ≤ ∑ e ∈ T, DoublingMST.edgeCost d e := Finset.sum_le_sum hedge
