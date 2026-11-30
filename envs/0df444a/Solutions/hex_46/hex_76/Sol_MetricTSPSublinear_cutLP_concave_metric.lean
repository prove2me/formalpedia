-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_concave_metric
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:02:10.293767+00:00
-- url     : https://prove2.me/submissions/69341bda-e94b-46f2-b497-8ebccb41cb0b

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

open MetricTSPSublinear in
theorem solution {n : ℕ} (d₁ d₂ : Fin n → Fin n → ℝ) (hd₁ : DoublingMST.IsMetric d₁)
    (hd₂ : DoublingMST.IsMetric d₂) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (S : Finset (Fin n)) :
    a * cutLP d₁ S + b * cutLP d₂ S ≤ cutLP (fun u v => a * d₁ u v + b * d₂ u v) S := by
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
  set dc : Fin n → Fin n → ℝ := fun u v => a * d₁ u v + b * d₂ u v with hdc
  have hcomb : ∀ e, DoublingMST.edgeCost dc e =
      a * DoublingMST.edgeCost d₁ e + b * DoublingMST.edgeCost d₂ e := by
    intro e
    induction e with
    | _ u v =>
      rw [hcmk d₁ hd₁, hcmk d₂ hd₂]
      show min (dc u v) (dc v u) = _
      simp only [hdc]
      rw [hd₁.2.1 v u, hd₂.2.1 v u, min_self]
  have hbdd : ∀ (D : Fin n → Fin n → ℝ), DoublingMST.IsMetric D →
      BddBelow {t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧
        t = ∑ e ∈ pairsIn S, DoublingMST.edgeCost D e * x e} := by
    intro D hD
    refine ⟨0, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    exact Finset.sum_nonneg (fun e _ => mul_nonneg (hc0 D hD e) (hx.1 e))
  have hne : ({t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible S x ∧
        t = ∑ e ∈ pairsIn S, DoublingMST.edgeCost dc e * x e}).Nonempty := by
    refine ⟨_, fun _ => 1, ⟨fun _ => zero_le_one, fun A hA hAne hA' => ?_⟩, rfl⟩
    obtain ⟨p, hp⟩ := hAne
    obtain ⟨q, hq, hqA⟩ : ∃ q ∈ S, q ∉ A := by
      by_contra h; push Not at h; exact hA' (Finset.Subset.antisymm hA h)
    have hmem : s(p, q) ∈ cutEdges S A := by
      unfold cutEdges
      exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr
        ⟨hp, Finset.mem_sdiff.mpr ⟨hq, hqA⟩⟩, rfl⟩
    exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem
  show a * cutLP d₁ S + b * cutLP d₂ S ≤ cutLP dc S
  unfold cutLP
  refine le_csInf hne ?_
  rintro t ⟨x, hx, rfl⟩
  have h1 := csInf_le (hbdd d₁ hd₁) ⟨x, hx, rfl⟩
  have h2 := csInf_le (hbdd d₂ hd₂) ⟨x, hx, rfl⟩
  have heq : ∑ e ∈ pairsIn S, DoublingMST.edgeCost dc e * x e =
      a * ∑ e ∈ pairsIn S, DoublingMST.edgeCost d₁ e * x e +
        b * ∑ e ∈ pairsIn S, DoublingMST.edgeCost d₂ e * x e := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [hcomb]; ring
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
