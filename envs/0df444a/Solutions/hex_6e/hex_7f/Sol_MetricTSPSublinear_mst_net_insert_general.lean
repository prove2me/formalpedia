-- Prove2me | solution 1 for MetricTSPSublinear.mst_net_insert_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:10:54.123588+00:00
-- url     : https://prove2.me/submissions/712aeff8-6ddf-44b1-80f7-417bd24634e9

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card
import Theorems.hex_d8.hex_b4.Thm_MetricTSPSublinear_mst_le_connected

open CombOpt.SpanningTree

namespace MstNGAux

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

end MstNGAux

open MetricTSPSublinear MstNGAux in
theorem solution {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι : Fin m → Fin n) (ρ : Fin n → Fin m) :
    DoublingMST.mstWeight d ≤ DoublingMST.mstWeight (fun i j => d (ι i) (ι j)) +
      ∑ v ∈ Finset.univ.filter (fun v => v ∉ Set.range ι), d v (ι (ρ v)) := by
  classical
  have hnn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hc0 : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ x y => rw [hcmk]; exact hnn x y
  set a0 : Fin m := ⟨0, hm⟩
  set R := Finset.univ.filter (fun v => v ∉ Set.range ι) with hR
  have key : ∀ T : Finset (Sym2 (Fin m)), (DoublingMST.completeGraph m).IsSpanningTree T →
      DoublingMST.mstWeight d ≤ DoublingMST.treeWeight (fun i j => d (ι i) (ι j)) T +
        ∑ v ∈ R, d v (ι (ρ v)) := by
    intro T hT
    set E := T.image (Sym2.map ι) with hE
    set A := R.image (fun v => s(v, ι (ρ v))) with hA
    set F := E ∪ A with hF
    have hsubE : ∀ e ∈ E, e ∈ F := fun e he => Finset.mem_union_left _ he
    have hAmem : ∀ v ∈ R, s(v, ι (ρ v)) ∈ F :=
      fun v hv => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
    have to_hub : ∀ u, ∃ q : (DoublingMST.completeGraph n).Walk u (ι a0), ∀ e ∈ q.edges, e ∈ F := by
      intro u
      by_cases hu : u ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hu
        obtain ⟨p, hp⟩ := hT.1 x a0
        obtain ⟨q, hq⟩ := walk_map ι T p hp
        exact ⟨q, fun e he => hsubE e (hq e he)⟩
      · have huR : u ∈ R := by rw [hR, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hu⟩
        obtain ⟨p, hp⟩ := hT.1 (ρ u) a0
        obtain ⟨q, hq⟩ := walk_map ι T p hp
        refine ⟨.cons s(u, ι (ρ u)) rfl q, fun e he => ?_⟩
        simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he
        rcases he with h | h
        · rw [h]; exact hAmem u huR
        · exact hsubE e (hq e h)
    have from_hub : ∀ u, ∃ q : (DoublingMST.completeGraph n).Walk (ι a0) u, ∀ e ∈ q.edges, e ∈ F := by
      intro u
      by_cases hu : u ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hu
        obtain ⟨p, hp⟩ := hT.1 a0 x
        obtain ⟨q, hq⟩ := walk_map ι T p hp
        exact ⟨q, fun e he => hsubE e (hq e he)⟩
      · have huR : u ∈ R := by rw [hR, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hu⟩
        obtain ⟨p, hp⟩ := hT.1 a0 (ρ u)
        obtain ⟨q, hq⟩ := walk_map ι T p hp
        refine ⟨wappend q (.cons s(u, ι (ρ u)) Sym2.eq_swap (.nil _)), fun e he => ?_⟩
        rw [wappend_edges] at he
        rcases List.mem_append.mp he with h | h
        · exact hsubE e (hq e h)
        · simp [CombOpt.SpanningTree.Graph.Walk.edges] at h; rw [h]; exact hAmem u huR
    have hconn : (DoublingMST.completeGraph n).SpanConnected F := by
      intro u v
      obtain ⟨q1, hq1⟩ := to_hub u
      obtain ⟨q2, hq2⟩ := from_hub v
      refine ⟨wappend q1 q2, fun e he => ?_⟩
      rw [wappend_edges] at he
      rcases List.mem_append.mp he with h | h
      · exact hq1 e h
      · exact hq2 e h
    have hle := mst_le_connected d hc0 F hconn
    have hw : DoublingMST.treeWeight d F ≤ DoublingMST.treeWeight d E + DoublingMST.treeWeight d A := by
      unfold DoublingMST.treeWeight
      rw [hF, ← Finset.sum_union_inter]
      have : 0 ≤ ∑ e ∈ E ∩ A, DoublingMST.edgeCost d e := Finset.sum_nonneg (fun e _ => hc0 e)
      linarith
    have hwE : DoublingMST.treeWeight d E ≤ DoublingMST.treeWeight (fun i j => d (ι i) (ι j)) T := by
      unfold DoublingMST.treeWeight
      refine (Finset.sum_image_le_of_nonneg (fun e _ => hc0 e)).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl (fun e _ => ?_)
      induction e with | _ p q => rfl
    have hwA : DoublingMST.treeWeight d A ≤ ∑ v ∈ R, d v (ι (ρ v)) := by
      unfold DoublingMST.treeWeight
      refine (Finset.sum_image_le_of_nonneg (fun e _ => hc0 e)).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl (fun v _ => hcmk _ _)
    linarith
  obtain ⟨T₀, hT₀⟩ := exists_tree m hm
  have : DoublingMST.mstWeight d - ∑ v ∈ R, d v (ι (ρ v)) ≤
      DoublingMST.mstWeight (fun i j => d (ι i) (ι j)) := by
    conv_rhs => unfold DoublingMST.mstWeight
    refine le_csInf ⟨_, T₀, hT₀, rfl⟩ ?_
    rintro w ⟨T, hT, rfl⟩
    have := key T hT
    linarith
  linarith
