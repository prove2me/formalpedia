-- Prove2me | solution 1 for MetricTSPSublinear.cycle_metric_mst
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:55:09.531759+00:00
-- url     : https://prove2.me/submissions/35feda7e-eadb-49b9-9137-bf2ccade1510

import Theorems.hex_92.hex_eb.Thm_MetricTSPSublinear_mst_ge_min_dist
import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card

open CombOpt.SpanningTree

namespace CycleMstAux

theorem cyc_tri (n a b c : ℝ) (ha : 0 ≤ a) (ha' : a < n) (hb : 0 ≤ b) (hb' : b < n)
    (hc : 0 ≤ c) (hc' : c < n) :
    min |a - c| (n - |a - c|) ≤ min |a - b| (n - |a - b|) + min |b - c| (n - |b - c|) := by
  have key : ∀ p q r s t u : ℝ, (p ≤ r + t ∨ q ≤ r + t) → (p ≤ r + u ∨ q ≤ r + u) →
      (p ≤ s + t ∨ q ≤ s + t) → (p ≤ s + u ∨ q ≤ s + u) → min p q ≤ min r s + min t u := by
    intro p q r s t u h1 h2 h3 h4
    rcases min_cases r s with ⟨hr, _⟩ | ⟨hr, _⟩ <;> rcases min_cases t u with ⟨ht, _⟩ | ⟨ht, _⟩ <;>
      rw [hr, ht]
    · rcases h1 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans h
    · rcases h2 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans h
    · rcases h3 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans h
    · rcases h4 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans h
  apply key <;>
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, h1, h2, h3] <;>
    first
    | (left; linarith)
    | (right; linarith)

def wappend {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (wappend p q)

theorem wappend_edges {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → (p : G.Walk u v) →
    (q : G.Walk v w) → (wappend p q).edges = p.edges ++ q.edges
  | _, _, _, .nil _, q => rfl
  | _, _, _, .cons e h p, q => by
    show e :: (wappend p q).edges = e :: (p.edges ++ q.edges)
    rw [wappend_edges p q]

end CycleMstAux

open MetricTSPSublinear CycleMstAux in
theorem solution (n : ℕ) (hn : 3 ≤ n) :
    DoublingMST.mstWeight (fun i j : Fin n =>
        min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)) = (n : ℝ) - 1 := by
  classical
  set c : Fin n → Fin n → ℝ := fun i j =>
    min |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ((n : ℝ) - |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) with hc
  have hlt : ∀ i j : Fin n, |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| < n := by
    intro i j
    have hi : ((i : ℕ) : ℝ) < n := by exact_mod_cast i.isLt
    have hj : ((j : ℕ) : ℝ) < n := by exact_mod_cast j.isLt
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    rw [abs_lt]; constructor <;> linarith
  have hmet : DoublingMST.IsMetric c := by
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩
    · constructor
      · intro h
        have h' : |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| = 0 := by
          rcases min_cases |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| ((n : ℝ) - |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)|)
            with ⟨h1, _⟩ | ⟨h1, _⟩
          · simp only [hc] at h; rw [h1] at h; exact h
          · simp only [hc] at h; rw [h1] at h; have := hlt x y; linarith
        rw [abs_eq_zero, sub_eq_zero, Nat.cast_inj] at h'
        exact Fin.val_inj.mp h'
      · rintro rfl; simp [hc]
    · simp only [hc]; rw [abs_sub_comm]
    · exact cyc_tri n _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast x.isLt) (Nat.cast_nonneg _)
        (by exact_mod_cast y.isLt) (Nat.cast_nonneg _) (by exact_mod_cast z.isLt)
  have hmin : ∀ u v : Fin n, u ≠ v → 1 ≤ c u v := by
    intro u v huv
    have hne : ((u : ℕ) : ℝ) ≠ ((v : ℕ) : ℝ) := by
      intro h; exact huv (Fin.ext (by exact_mod_cast h))
    have h1 : (1 : ℝ) ≤ |((u : ℕ) : ℝ) - ((v : ℕ) : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with h | h
      · have : ((u : ℕ) : ℝ) + 1 ≤ (v : ℕ) := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : ((v : ℕ) : ℝ) + 1 ≤ (u : ℕ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : (1 : ℝ) ≤ (n : ℝ) - |((u : ℕ) : ℝ) - ((v : ℕ) : ℝ)| := by
      have hu : ((u : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast u.isLt
      have hv : ((v : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast v.isLt
      have hu0 : (0 : ℝ) ≤ (u : ℕ) := Nat.cast_nonneg _
      have hv0 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
      rcases abs_cases (((u : ℕ) : ℝ) - ((v : ℕ) : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    exact le_min h1 h2
  have hlow := mst_ge_min_dist (by omega) c hmet 1 hmin
  simp only [mul_one] at hlow
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- the path spanning tree
  set T : Finset (Sym2 (Fin (m + 1))) := Finset.univ.image (fun i : Fin m => s(i.castSucc, i.succ))
    with hT
  have hmemT : ∀ i : Fin m, s(i.castSucc, i.succ) ∈ T := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hfrom0 : ∀ v : Fin (m + 1), ∃ q : (DoublingMST.completeGraph (m + 1)).Walk 0 v,
      ∀ e ∈ q.edges, e ∈ T := by
    intro v
    induction v using Fin.induction with
    | zero => exact ⟨CombOpt.SpanningTree.Graph.Walk.nil 0, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨wappend q (CombOpt.SpanningTree.Graph.Walk.cons (G := DoublingMST.completeGraph (m + 1))
        s(k.castSucc, k.succ) rfl (CombOpt.SpanningTree.Graph.Walk.nil _)), ?_⟩
      intro e he
      rw [wappend_edges] at he
      rcases List.mem_append.mp he with h | h
      · exact hq e h
      · simp [CombOpt.SpanningTree.Graph.Walk.edges] at h; rw [h]; exact hmemT k
  have hto0 : ∀ v : Fin (m + 1), ∃ q : (DoublingMST.completeGraph (m + 1)).Walk v 0,
      ∀ e ∈ q.edges, e ∈ T := by
    intro v
    induction v using Fin.induction with
    | zero => exact ⟨CombOpt.SpanningTree.Graph.Walk.nil 0, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨CombOpt.SpanningTree.Graph.Walk.cons s(k.castSucc, k.succ) Sym2.eq_swap q, ?_⟩
      intro e he
      simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he
      rcases he with h | h
      · rw [h]; exact hmemT k
      · exact hq e h
  have hconn : (DoublingMST.completeGraph (m + 1)).SpanConnected T := by
    intro u v
    obtain ⟨q1, hq1⟩ := hto0 u
    obtain ⟨q2, hq2⟩ := hfrom0 v
    refine ⟨wappend q1 q2, fun e he => ?_⟩
    rw [wappend_edges] at he
    rcases List.mem_append.mp he with h | h
    · exact hq1 e h
    · exact hq2 e h
  have hTcard : (T.card : ℤ) = Fintype.card (Fin (m + 1)) - 1 := by
    rw [hT, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    · push_cast; ring
    · intro i j hij
      simp only at hij
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective m h1
      · have := congrArg Fin.val h1
        have := congrArg Fin.val h2
        simp at *; omega
  have hTsp : (DoublingMST.completeGraph (m + 1)).IsSpanningTree T :=
    (isSpanningTree_iff_card _ T hconn).mpr hTcard
  have hTw : DoublingMST.treeWeight c T = (m : ℝ) := by
    unfold DoublingMST.treeWeight
    rw [hT, Finset.sum_image]
    · have : ∀ i : Fin m, DoublingMST.edgeCost c s(i.castSucc, i.succ) = 1 := by
        intro i
        show min (c _ _) (c _ _) = 1
        have e1 : c i.castSucc i.succ = 1 := by
          simp only [hc, Fin.val_castSucc, Fin.val_succ]
          push_cast
          rw [show ((i : ℕ) : ℝ) - ((i : ℕ) + 1) = -1 by ring, abs_neg, abs_one]
          apply min_eq_left
          have : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
          push_cast at this; linarith
        rw [hmet.2.1 i.succ i.castSucc, e1, min_self]
      simp [this]
    · intro i _ j _ hij
      simp only at hij
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective m h1
      · have := congrArg Fin.val h1
        have := congrArg Fin.val h2
        simp at *; omega
  have hc0 : ∀ e, 0 ≤ DoublingMST.edgeCost c e := by
    intro e
    induction e with
    | _ a b =>
      have hnn : ∀ u v, 0 ≤ c u v := by
        intro u v
        have h := hmet.2.2 u v u
        rw [(hmet.1 u u).2 rfl, hmet.2.1 v u] at h
        linarith
      exact le_min (hnn a b) (hnn b a)
  have hup : DoublingMST.mstWeight c ≤ (m : ℝ) := by
    unfold DoublingMST.mstWeight
    rw [← hTw]
    refine csInf_le ⟨0, ?_⟩ ⟨T, hTsp, rfl⟩
    rintro w ⟨T', _, rfl⟩
    exact Finset.sum_nonneg (fun e _ => hc0 e)
  push_cast at hlow ⊢
  linarith
