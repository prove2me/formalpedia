-- Prove2me | solution 1 for MetricTSPSublinear.mst_unique_distinct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:45:43.505129+00:00
-- url     : https://prove2.me/submissions/71349e40-02e3-48aa-b210-e4d23d9f564f

import Theorems.hex_50.hex_ac.Thm_MetricTSPSublinear_mst_path_bottleneck

open scoped Classical in
theorem solution {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ)
    (hw : ∀ e f : Sym2 (Fin (m + 1)), ¬ e.IsDiag → ¬ f.IsDiag → w e = w f → e = f)
    (T₁ T₂ : SimpleGraph (Fin (m + 1))) (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (hmin₁ : ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
      ∑ e ∈ T₁.edgeFinset, w e ≤ ∑ e ∈ T.edgeFinset, w e)
    (hmin₂ : ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
      ∑ e ∈ T₂.edgeFinset, w e ≤ ∑ e ∈ T.edgeFinset, w e) :
    T₁ = T₂ := by
  have bott : ∀ R : SimpleGraph (Fin (m + 1)), R.IsTree →
      (∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
        ∑ e ∈ R.edgeFinset, w e ≤ ∑ e ∈ T.edgeFinset, w e) →
      ∀ x y, ∃ p : R.Walk x y, ∀ e ∈ p.edges, w e ≤ w s(x, y) := by
    intro R hR hm x y
    obtain ⟨p, hp⟩ := MetricTSPSublinear.mst_path_bottleneck (fun e => -w e) R hR
      (fun T hT => by simp only [Finset.sum_neg_distrib]; linarith [hm T hT]) x y
    exact ⟨p, fun e he => by linarith [hp e he]⟩
  have key : ∀ A B : SimpleGraph (Fin (m + 1)), A.IsTree → B.IsTree →
      (∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
        ∑ e ∈ A.edgeFinset, w e ≤ ∑ e ∈ T.edgeFinset, w e) →
      (∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
        ∑ e ∈ B.edgeFinset, w e ≤ ∑ e ∈ T.edgeFinset, w e) →
      ∀ a b, B.Adj a b → A.Adj a b := by
    intro A B hA hB hmA hmB a b hab
    by_contra hnab
    have hdiag_ab : ¬ s(a, b).IsDiag := by simpa using hab.ne
    obtain ⟨p, hp⟩ := bott A hA hmA a b
    have hlt : ∀ e ∈ p.edges, w e < w s(a, b) := by
      intro e he
      refine lt_of_le_of_ne (hp e he) (fun heq => ?_)
      have heA : e ∈ A.edgeSet := p.edges_subset_edgeSet he
      have := hw e s(a, b) (A.not_isDiag_of_mem_edgeSet heA) hdiag_ab heq
      subst this
      exact hnab heA
    have hbr : ¬ (B.deleteEdges {s(a, b)}).Reachable a b :=
      SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hB.isAcyclic hab)
    obtain ⟨dd, hdd, hx, hy⟩ := p.exists_boundary_dart
      {x | (B.deleteEdges {s(a, b)}).Reachable a x} (SimpleGraph.Reachable.refl a) hbr
    simp only [Set.mem_ofPred_eq] at hx hy
    have hfp : s(dd.fst, dd.snd) ∈ p.edges := by
      have : dd.edge ∈ p.edges := List.mem_map_of_mem hdd
      simpa [SimpleGraph.Dart.edge] using this
    have hf_lt := hlt _ hfp
    have hne : s(dd.fst, dd.snd) ≠ s(a, b) := by
      intro h
      apply hnab
      have hA' : s(dd.fst, dd.snd) ∈ A.edgeSet := dd.adj
      rw [h] at hA'
      exact hA'
    have hfB : ¬ B.Adj dd.fst dd.snd := by
      intro hBxy
      apply hy
      have h2 : (B.deleteEdges {s(a, b)}).Adj dd.fst dd.snd := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hBxy, by simpa using hne⟩
      exact hx.trans h2.reachable
    obtain ⟨q, hq⟩ := bott B hB hmB dd.fst dd.snd
    have hab_q : s(a, b) ∈ q.edges := by
      by_contra hnot
      apply hy
      have q' := q.toDeleteEdges {s(a, b)} (fun e he => by
        simp only [Set.mem_singleton_iff]
        rintro rfl
        exact hnot he)
      exact hx.trans ⟨q'⟩
    have := hq _ hab_q
    linarith
  ext a b
  exact ⟨key T₂ T₁ h₂ h₁ hmin₂ hmin₁ a b, key T₁ T₂ h₁ h₂ hmin₁ hmin₂ a b⟩
