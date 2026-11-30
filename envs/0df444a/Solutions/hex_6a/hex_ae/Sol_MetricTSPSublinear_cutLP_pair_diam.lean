-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_pair_diam
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:21:57.707533+00:00
-- url     : https://prove2.me/submissions/e2c3e526-f2d0-46b5-95e9-45d264091dd7

import Theorems.hex_85.hex_87.Thm_MetricTSPSublinear_cutLP_mono

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (∀ u v : Fin n, u ≠ v → cutLP d {u, v} = d u v) ∧
    ∀ (S : Finset (Fin n)), ∀ u ∈ S, ∀ v ∈ S, d u v ≤ cutLP d S := by
  classical
  have hdn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hc : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ u v => exact le_min (hdn u v) (hdn v u)
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hbdd : ∀ W : Finset (Fin n), BddBelow {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible W x ∧
      t = ∑ e ∈ pairsIn W, DoublingMST.edgeCost d e * x e} := by
    intro W
    refine ⟨0, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (hc e) (hx.1 e))
  have hpair : ∀ u v : Fin n, u ≠ v → cutLP d {u, v} = d u v := by
    intro u v huv
    have hP : pairsIn ({u, v} : Finset (Fin n)) = {s(u, v)} := by
      ext e
      induction e with
      | _ a b =>
        simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Finset.mem_insert,
          Finset.mem_singleton, Sym2.mk_isDiag_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨⟨ha | ha, hb | hb⟩, hab⟩ <;> subst ha <;> subst hb <;> simp_all
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [huv, Ne.symm huv]
    have hfeas1 : IsCutFeasible ({u, v} : Finset (Fin n)) (fun _ => 1) := by
      refine ⟨fun _ => zero_le_one, fun A hA hAne hA' => ?_⟩
      obtain ⟨a, ha⟩ := hAne
      obtain ⟨b, hb, hbA⟩ : ∃ b ∈ ({u, v} : Finset (Fin n)), b ∉ A := by
        by_contra h; push Not at h; exact hA' (Finset.Subset.antisymm hA h)
      have hmem : s(a, b) ∈ cutEdges {u, v} A := by
        unfold cutEdges
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
          ⟨ha, Finset.mem_sdiff.mpr ⟨hb, hbA⟩⟩, rfl⟩
      exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem
    apply le_antisymm
    · refine (csInf_le (hbdd _) ⟨fun _ => 1, hfeas1, rfl⟩).trans ?_
      rw [hP, Finset.sum_singleton, hcmk, mul_one]
    · refine le_csInf ⟨_, _, hfeas1, rfl⟩ ?_
      rintro t ⟨x, hx, rfl⟩
      have hcut : cutEdges ({u, v} : Finset (Fin n)) {u} = {s(u, v)} := by
        unfold cutEdges
        have : ({u, v} : Finset (Fin n)) \ {u} = {v} := by
          ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact absurd h1 h2
            · exact h1
          · rintro rfl; exact ⟨Or.inr rfl, Ne.symm huv⟩
        rw [this, Finset.singleton_product_singleton, Finset.image_singleton]
      have h1 := hx.2 {u} (by simp) (Finset.singleton_nonempty u) (by
        intro h
        have : v ∈ ({u} : Finset (Fin n)) := by rw [h]; simp
        simp at this; exact huv this.symm)
      rw [hcut, Finset.sum_singleton] at h1
      rw [hP, Finset.sum_singleton, hcmk]
      nlinarith [hdn u v]
  refine ⟨hpair, fun S u hu v hv => ?_⟩
  by_cases huv : u = v
  · subst huv
    rw [(hd.1 u u).2 rfl]
    have h0 : cutLP d (∅ : Finset (Fin n)) = 0 := by
      unfold cutLP
      have : {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible (∅ : Finset (Fin n)) x ∧
          t = ∑ e ∈ pairsIn (∅ : Finset (Fin n)), DoublingMST.edgeCost d e * x e} = {0} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, -, rfl⟩; simp [pairsIn]
        · rintro rfl
          refine ⟨fun _ => 0, ⟨fun _ => le_refl 0, fun A hA hne _ => ?_⟩, by simp [pairsIn]⟩
          exact absurd (Finset.subset_empty.mp hA) (Finset.nonempty_iff_ne_empty.mp hne)
      rw [this, csInf_singleton]
    rw [← h0]
    exact cutLP_mono d hd ∅ S (Finset.empty_subset _)
  · rw [← hpair u v huv]
    exact cutLP_mono d hd {u, v} S (by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
