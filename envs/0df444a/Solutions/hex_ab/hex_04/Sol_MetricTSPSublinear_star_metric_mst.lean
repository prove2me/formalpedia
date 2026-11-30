-- Prove2me | solution 1 for MetricTSPSublinear.star_metric_mst
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:46:12.444485+00:00
-- url     : https://prove2.me/submissions/087d03e5-28b1-49cc-8f6d-fd3130866b2c

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card

open CombOpt.SpanningTree

namespace StarMstAux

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

end StarMstAux

open StarMstAux in
theorem solution {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (r : Fin n → ℝ) (hr : ∀ v, 0 ≤ r v) (hstar : ∀ u v, u ≠ v → d u v = r u + r v)
    (c : Fin n) (hc : ∀ v, r c ≤ r v) :
    DoublingMST.mstWeight d = ∑ v, r v + ((n : ℝ) - 2) * r c := by
  classical
  haveI : Nonempty (Fin n) := ⟨c⟩
  have hcost : ∀ a b : Fin n, a ≠ b → DoublingMST.edgeCost d s(a, b) = r a + r b := by
    intro a b hab
    show min (d a b) (d b a) = r a + r b
    rw [hd.2.1 b a, min_self, hstar a b hab]
  -- incidence sum of a non-loop edge
  have hinc : ∀ a b : Fin n, a ≠ b → ∑ v, (if v ∈ s(a, b) then r v else 0) = r a + r b := by
    intro a b hab
    rw [← Finset.sum_filter]
    have : Finset.univ.filter (fun v => v ∈ s(a, b)) = {a, b} := by
      ext v; simp [Sym2.mem_iff]
    rw [this, Finset.sum_pair hab]
  have hinc1 : ∀ a b : Fin n, a ≠ b → ∑ v, (if v ∈ s(a, b) then (1 : ℝ) else 0) = 2 := by
    intro a b hab
    have := hinc a b hab
    rw [← Finset.sum_filter]
    have h2 : Finset.univ.filter (fun v => v ∈ s(a, b)) = {a, b} := by
      ext v; simp [Sym2.mem_iff]
    rw [h2, Finset.sum_pair hab]; norm_num
  -- lower bound for every spanning tree
  have hlow : ∀ T : Finset (Sym2 (Fin n)), (DoublingMST.completeGraph n).IsSpanningTree T →
      ∑ v, r v + ((n : ℝ) - 2) * r c ≤ DoublingMST.treeWeight d T := by
    intro T hT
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
    have hdeg : ∀ v : Fin n, 1 ≤ (T.filter (fun e => v ∈ e)).card := by
      intro v
      obtain ⟨u, hu⟩ : ∃ u : Fin n, u ≠ v := by
        by_contra h
        push Not at h
        have : (Finset.univ : Finset (Fin n)).card ≤ 1 :=
          Finset.card_le_one.mpr (fun x _ y _ => (h x).trans (h y).symm)
        simp at this; omega
      obtain ⟨p, hp⟩ := hT.1 v u
      cases p with
      | nil => exact absurd rfl hu
      | cons e h q =>
        apply Finset.card_pos.mpr
        refine ⟨e, Finset.mem_filter.mpr ⟨hp e (by simp [CombOpt.SpanningTree.Graph.Walk.edges]), ?_⟩⟩
        have he : e = s(v, _) := h
        rw [he]; exact Sym2.mem_mk_left _ _
    have hTcard := (isSpanningTree_iff_card _ T hT.1).mp hT
    rw [Fintype.card_fin] at hTcard
    have hTcardR : (T.card : ℝ) = (n : ℝ) - 1 := by
      have := congrArg (Int.cast : ℤ → ℝ) hTcard; push_cast at this; exact this
    -- handshake identities
    have hw : DoublingMST.treeWeight d T = ∑ v, r v * ((T.filter (fun e => v ∈ e)).card : ℝ) := by
      unfold DoublingMST.treeWeight
      have : ∀ e ∈ T, DoublingMST.edgeCost d e = ∑ v, (if v ∈ e then r v else 0) := by
        intro e he
        have hnd := hnoloop e he
        induction e with
        | _ a b =>
          rw [Sym2.mk_isDiag_iff] at hnd
          rw [hcost a b hnd, hinc a b hnd]
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsumdeg : ∑ v, ((T.filter (fun e => v ∈ e)).card : ℝ) = 2 * ((n : ℝ) - 1) := by
      have : ∀ v : Fin n, ((T.filter (fun e => v ∈ e)).card : ℝ) =
          ∑ e ∈ T, (if v ∈ e then (1 : ℝ) else 0) := by
        intro v; rw [← Finset.sum_filter]; simp
      rw [Finset.sum_congr rfl (fun v _ => this v), Finset.sum_comm]
      have h2 : ∀ e ∈ T, ∑ v, (if v ∈ e then (1 : ℝ) else 0) = 2 := by
        intro e he
        have hnd := hnoloop e he
        induction e with
        | _ a b => rw [Sym2.mk_isDiag_iff] at hnd; exact hinc1 a b hnd
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, hTcardR]; ring
    rw [hw]
    have hterm : ∀ v, r v + r c * (((T.filter (fun e => v ∈ e)).card : ℝ) - 1) ≤
        r v * ((T.filter (fun e => v ∈ e)).card : ℝ) := by
      intro v
      have h1 : (1 : ℝ) ≤ ((T.filter (fun e => v ∈ e)).card : ℝ) := by exact_mod_cast hdeg v
      nlinarith [hc v]
    calc ∑ v, r v + ((n : ℝ) - 2) * r c
        = ∑ v, (r v + r c * (((T.filter (fun e => v ∈ e)).card : ℝ) - 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsumdeg]
          simp; ring
      _ ≤ ∑ v, r v * ((T.filter (fun e => v ∈ e)).card : ℝ) := Finset.sum_le_sum (fun v _ => hterm v)
  -- the star tree centred at c
  set Tc : Finset (Sym2 (Fin n)) := (Finset.univ.erase c).image (fun v => s(c, v)) with hTc
  have hinj : Set.InjOn (fun v => s(c, v)) (Finset.univ.erase c : Finset (Fin n)) := by
    intro x _ y _ h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · rw [← h1, h2]
  have hmem : ∀ v, v ≠ c → s(c, v) ∈ Tc :=
    fun v hv => Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩
  have to_c : ∀ u, ∃ q : (DoublingMST.completeGraph n).Walk u c, ∀ e ∈ q.edges, e ∈ Tc := by
    intro u
    by_cases hu : u = c
    · subst hu; exact ⟨.nil _, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    · refine ⟨.cons s(c, u) Sym2.eq_swap (.nil _), fun e he => ?_⟩
      simp [CombOpt.SpanningTree.Graph.Walk.edges] at he; rw [he]; exact hmem u hu
  have from_c : ∀ u, ∃ q : (DoublingMST.completeGraph n).Walk c u, ∀ e ∈ q.edges, e ∈ Tc := by
    intro u
    by_cases hu : u = c
    · subst hu; exact ⟨.nil _, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    · refine ⟨.cons s(c, u) rfl (.nil _), fun e he => ?_⟩
      simp [CombOpt.SpanningTree.Graph.Walk.edges] at he; rw [he]; exact hmem u hu
  have hconn : (DoublingMST.completeGraph n).SpanConnected Tc := by
    intro u v
    obtain ⟨q1, hq1⟩ := to_c u
    obtain ⟨q2, hq2⟩ := from_c v
    refine ⟨wappend q1 q2, fun e he => ?_⟩
    rw [wappend_edges] at he
    rcases List.mem_append.mp he with h | h
    · exact hq1 e h
    · exact hq2 e h
  have hcardc : (Tc.card : ℤ) = Fintype.card (Fin n) - 1 := by
    rw [hTc, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    push_cast [show 1 ≤ n by omega]; ring
  have hspc : (DoublingMST.completeGraph n).IsSpanningTree Tc :=
    (isSpanningTree_iff_card _ _ hconn).mpr hcardc
  have hwc : DoublingMST.treeWeight d Tc = ∑ v, r v + ((n : ℝ) - 2) * r c := by
    unfold DoublingMST.treeWeight
    rw [hTc, Finset.sum_image hinj]
    rw [Finset.sum_congr rfl (fun v hv => hcost c v (Finset.ne_of_mem_erase hv).symm)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    push_cast [show 1 ≤ n by omega]; ring
  have hc0 : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ a b =>
      show 0 ≤ min (d a b) (d b a)
      have hnn : ∀ u v, 0 ≤ d u v := by
        intro u v
        have h := hd.2.2 u v u
        rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
        linarith
      exact le_min (hnn a b) (hnn b a)
  apply le_antisymm
  · rw [← hwc]
    refine csInf_le ⟨0, ?_⟩ ⟨Tc, hspc, rfl⟩
    rintro w ⟨T', _, rfl⟩
    exact Finset.sum_nonneg (fun e _ => hc0 e)
  · unfold DoublingMST.mstWeight
    refine le_csInf ⟨_, Tc, hspc, rfl⟩ ?_
    rintro w ⟨T, hT, rfl⟩
    exact hlow T hT
