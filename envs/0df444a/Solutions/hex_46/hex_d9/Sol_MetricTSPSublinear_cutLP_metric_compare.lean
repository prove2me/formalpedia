-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_metric_compare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:15:57.703782+00:00
-- url     : https://prove2.me/submissions/126cc158-9bca-402c-9d8f-5aa7baa762dd

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n : ℕ} (d d' : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (hd' : DoublingMST.IsMetric d') (c : ℝ) (hc : 0 ≤ c)
    (hle : ∀ u v, d u v ≤ d' u v) (hge : ∀ u v, d' u v ≤ c * d u v) (S : Finset (Fin n)) :
    cutLP d S ≤ cutLP d' S ∧ cutLP d' S ≤ c * cutLP d S := by
  classical
  have hdn : ∀ (D : Fin n → Fin n → ℝ), DoublingMST.IsMetric D → ∀ u v, 0 ≤ D u v := by
    intro D hD u v
    have h := hD.2.2 u v u
    rw [(hD.1 u u).2 rfl, hD.2.1 v u] at h
    linarith
  have hcmk : ∀ (D : Fin n → Fin n → ℝ), DoublingMST.IsMetric D → ∀ u v,
      DoublingMST.edgeCost D s(u, v) = D u v := by
    intro D hD u v
    show min (D u v) (D v u) = D u v
    rw [hD.2.1 v u, min_self]
  have hc0 : ∀ (D : Fin n → Fin n → ℝ), DoublingMST.IsMetric D → ∀ e, 0 ≤ DoublingMST.edgeCost D e := by
    intro D hD e
    induction e with
    | _ u v => rw [hcmk D hD]; exact hdn D hD u v
  have hc1 : ∀ e, DoublingMST.edgeCost d e ≤ DoublingMST.edgeCost d' e := by
    intro e
    induction e with
    | _ u v => rw [hcmk d hd, hcmk d' hd']; exact hle u v
  have hc2 : ∀ e, DoublingMST.edgeCost d' e ≤ c * DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ u v => rw [hcmk d hd, hcmk d' hd']; exact hge u v
  have hbdd : ∀ (D : Fin n → Fin n → ℝ), DoublingMST.IsMetric D →
      BddBelow {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧
        t = ∑ e ∈ pairsIn S, DoublingMST.edgeCost D e * x e} := by
    intro D hD
    refine ⟨0, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (hc0 D hD e) (hx.1 e))
  have hne : ∀ (D : Fin n → Fin n → ℝ),
      ({t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧
        t = ∑ e ∈ pairsIn S, DoublingMST.edgeCost D e * x e}).Nonempty := by
    intro D
    refine ⟨_, fun _ => 1, ⟨fun _ => zero_le_one, fun A hA hAne hA' => ?_⟩, rfl⟩
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb, hbA⟩ : ∃ b ∈ S, b ∉ A := by
      by_contra h; push Not at h; exact hA' (Finset.Subset.antisymm hA h)
    have hmem : s(a, b) ∈ cutEdges S A := by
      unfold cutEdges
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨ha, Finset.mem_sdiff.mpr ⟨hb, hbA⟩⟩, rfl⟩
    exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem
  have hK : ∀ D : Fin n → Fin n → ℝ, cutLP D S = sInf {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧
      t = ∑ e ∈ pairsIn S, DoublingMST.edgeCost D e * x e} := fun D => rfl
  constructor
  · rw [hK d, hK d']
    refine le_csInf (hne d') ?_
    rintro t ⟨x, hx, rfl⟩
    refine (csInf_le (hbdd d hd) ⟨x, hx, rfl⟩).trans ?_
    exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (hc1 e) (hx.1 e))
  · have hpt : ∀ x, IsCutFeasible S x →
        cutLP d' S ≤ c * ∑ e ∈ pairsIn S, DoublingMST.edgeCost d e * x e := by
      intro x hx
      rw [hK d']
      refine (csInf_le (hbdd d' hd') ⟨x, hx, rfl⟩).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun e _ => ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc2 e) (hx.1 e)
    rcases hc.eq_or_lt with h0 | hpos
    · subst h0
      have := hpt (fun _ => 1) ⟨fun _ => zero_le_one, fun A hA hAne hA' => by
        obtain ⟨t, ⟨x, hx, rfl⟩⟩ := hne d
        obtain ⟨a, ha⟩ := hAne
        obtain ⟨b, hb, hbA⟩ : ∃ b ∈ S, b ∉ A := by
          by_contra h; push Not at h; exact hA' (Finset.Subset.antisymm hA h)
        have hmem : s(a, b) ∈ cutEdges S A := by
          unfold cutEdges
          exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
            ⟨ha, Finset.mem_sdiff.mpr ⟨hb, hbA⟩⟩, rfl⟩
        exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem⟩
      simpa using this
    · by_contra hlt
      push Not at hlt
      have hlt' : cutLP d S < cutLP d' S / c := by
        rw [lt_div_iff₀ hpos]; linarith
      rw [hK d] at hlt'
      obtain ⟨t, ⟨x, hx, rfl⟩, htlt⟩ := exists_lt_of_csInf_lt (hne d) hlt'
      have h1 := hpt x hx
      rw [lt_div_iff₀ hpos] at htlt
      linarith
