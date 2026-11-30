-- Prove2me | solution 1 for MetricTSPSublinear.mst_contraction_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:57:35.539856+00:00
-- url     : https://prove2.me/submissions/8dd0e2bd-8b86-4f74-ac8b-14bf509b51dd

import Theorems.hex_d8.hex_b4.Thm_MetricTSPSublinear_mst_le_connected
import Theorems.hex_bb.hex_ab.Thm_MetricTSPSublinear_opt_attained
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric

open CombOpt.SpanningTree

namespace MstContrAux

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

end MstContrAux

open MetricTSPSublinear MstContrAux in
theorem solution {n m : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ) (d' : Fin m → Fin m → ℝ)
    (hd' : DoublingMST.IsMetric d') (φ : Fin n → Fin m) (hφ : Function.Surjective φ)
    (hlip : ∀ u v, d' (φ u) (φ v) ≤ d u v) :
    DoublingMST.mstWeight d' ≤ DoublingMST.mstWeight d := by
  classical
  have hnn : ∀ u v, 0 ≤ d' u v := by
    intro u v
    have h := hd'.2.2 u v u
    rw [(hd'.1 u u).2 rfl, hd'.2.1 v u] at h
    linarith
  have hc0 : ∀ e, 0 ≤ DoublingMST.edgeCost d' e := by
    intro e
    induction e with
    | _ a b => exact le_min (hnn a b) (hnn b a)
  obtain ⟨T, hT, hTw⟩ := (opt_attained hn d).2
  set F := T.image (Sym2.map φ) with hF
  have hconn : (DoublingMST.completeGraph m).SpanConnected F := by
    intro w1 w2
    obtain ⟨u1, rfl⟩ := hφ w1
    obtain ⟨u2, rfl⟩ := hφ w2
    obtain ⟨p, hp⟩ := hT.1 u1 u2
    exact walk_map φ T p hp
  have h1 := mst_le_connected d' hc0 F hconn
  have h2 : DoublingMST.treeWeight d' F ≤ ∑ e ∈ T, DoublingMST.edgeCost d' (Sym2.map φ e) := by
    unfold DoublingMST.treeWeight
    exact Finset.sum_image_le_of_nonneg (fun e _ => hc0 e)
  have h3 : ∑ e ∈ T, DoublingMST.edgeCost d' (Sym2.map φ e) ≤ DoublingMST.treeWeight d T := by
    unfold DoublingMST.treeWeight
    refine Finset.sum_le_sum (fun e _ => ?_)
    induction e with
    | _ a b =>
      show min (d' (φ a) (φ b)) (d' (φ b) (φ a)) ≤ min (d a b) (d b a)
      exact min_le_min (hlip a b) (hlip b a)
  rw [← hTw]
  linarith
