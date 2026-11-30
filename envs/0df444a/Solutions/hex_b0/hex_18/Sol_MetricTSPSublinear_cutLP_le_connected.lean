-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_le_connected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:46:16.033708+00:00
-- url     : https://prove2.me/submissions/b2d12d41-f47b-49d1-a370-92d50ea39765

import Theorems.hex_85.hex_87.Thm_MetricTSPSublinear_cutLP_mono

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (F : Finset (Sym2 (Fin n)))
    (hconn : ∀ u ∈ S, ∀ v ∈ S, (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).Reachable u v) :
    cutLP d S ≤ ∑ e ∈ F, DoublingMST.edgeCost d e := by
  have hdn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hc : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ u v => exact le_min (hdn u v) (hdn v u)
  have hFnn : 0 ≤ ∑ e ∈ F, DoublingMST.edgeCost d e := Finset.sum_nonneg (fun e _ => hc e)
  have hbdd : ∀ W : Finset (Fin n), BddBelow {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible W x ∧
      t = ∑ e ∈ pairsIn W, DoublingMST.edgeCost d e * x e} := by
    intro W
    refine ⟨0, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (hc e) (hx.1 e))
  rcases S.eq_empty_or_nonempty with hS | ⟨s₀, hs₀⟩
  · subst hS
    have : cutLP d (∅ : Finset (Fin n)) ≤ 0 := by
      refine csInf_le (hbdd ∅) ⟨fun _ => 0, ⟨fun _ => le_refl 0, fun A hA hne _ => ?_⟩, by simp⟩
      exact absurd (Finset.subset_empty.mp hA) (Finset.nonempty_iff_ne_empty.mp hne)
    linarith
  set G := SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n))) with hG
  set W : Finset (Fin n) := Finset.univ.filter (fun v => ∃ s ∈ S, G.Reachable s v) with hW
  have hmemW : ∀ v, v ∈ W ↔ ∃ s ∈ S, G.Reachable s v := by intro v; simp [hW]
  have hSW : S ⊆ W := fun s hs => (hmemW s).mpr ⟨s, hs, SimpleGraph.Reachable.refl s⟩
  set x : Sym2 (Fin n) → ℝ := fun e => if e ∈ F then 1 else 0 with hx
  have hfeas : IsCutFeasible W x := by
    refine ⟨fun e => by simp only [hx]; split_ifs <;> norm_num, fun A hAW hAne hAne' => ?_⟩
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hbW, hbA⟩ : ∃ b ∈ W, b ∉ A := by
      by_contra h; push Not at h
      exact hAne' (Finset.Subset.antisymm hAW h)
    obtain ⟨s, hs, hsa⟩ := (hmemW a).mp (hAW ha)
    obtain ⟨s', hs', hsb⟩ := (hmemW b).mp hbW
    have hab : G.Reachable a b := hsa.symm.trans ((hconn s hs s' hs').trans hsb)
    obtain ⟨p⟩ := hab
    obtain ⟨dd, -, h1, h2⟩ := p.exists_boundary_dart (A : Set (Fin n)) ha (by simpa using hbA)
    have hadj : s(dd.fst, dd.snd) ∈ (F : Set (Sym2 (Fin n))) ∧ dd.fst ≠ dd.snd :=
      (SimpleGraph.fromEdgeSet_adj _).mp dd.adj
    have h1' : dd.fst ∈ A := by simpa using h1
    have h2' : dd.snd ∉ A := by simpa using h2
    have hsndW : dd.snd ∈ W := by
      obtain ⟨t, ht, hta⟩ := (hmemW dd.fst).mp (hAW h1')
      exact (hmemW _).mpr ⟨t, ht, hta.trans (SimpleGraph.Adj.reachable dd.adj)⟩
    have hmem : s(dd.fst, dd.snd) ∈ cutEdges W A := by
      unfold cutEdges
      exact Finset.mem_image.mpr ⟨(dd.fst, dd.snd), Finset.mem_product.mpr
        ⟨h1', Finset.mem_sdiff.mpr ⟨hsndW, h2'⟩⟩, rfl⟩
    have hxe : x s(dd.fst, dd.snd) = 1 := by simp only [hx]; rw [if_pos (Finset.mem_coe.mp hadj.1)]
    rw [← hxe]
    exact Finset.single_le_sum (f := x) (fun e _ => by simp only [hx]; split_ifs <;> norm_num) hmem
  have hW_le : cutLP d W ≤ ∑ e ∈ F, DoublingMST.edgeCost d e := by
    refine le_trans (csInf_le (hbdd W) ⟨x, hfeas, rfl⟩) ?_
    calc ∑ e ∈ pairsIn W, DoublingMST.edgeCost d e * x e
        = ∑ e ∈ (pairsIn W).filter (fun e => e ∈ F), DoublingMST.edgeCost d e := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          simp only [hx]; split_ifs <;> simp
      _ ≤ ∑ e ∈ F, DoublingMST.edgeCost d e :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun e he => (Finset.mem_filter.mp he).2)
            (fun e _ _ => hc e)
  exact (cutLP_mono d hd S W hSW).trans hW_le
