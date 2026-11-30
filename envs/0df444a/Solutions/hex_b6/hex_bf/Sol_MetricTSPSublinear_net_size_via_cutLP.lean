-- Prove2me | solution 1 for MetricTSPSublinear.net_size_via_cutLP
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:05:05.41174+00:00
-- url     : https://prove2.me/submissions/59340bb1-65c9-4501-b457-0bf429b20f7c

import Theorems.hex_c7.hex_5f.Thm_MetricTSPSublinear_cut_feasible_total
import Theorems.hex_85.hex_87.Thm_MetricTSPSublinear_cutLP_mono
import Theorems.hex_d2.hex_85.Thm_MetricTSPSublinear_claim_3_2

open MetricTSPSublinear in
theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (N : Finset (Fin n)) (hN : 2 ≤ N.card) (r : ℝ) (hr : 0 ≤ r)
    (hsep : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → r < d u v) :
    (N.card : ℝ) * r ≤ 2 * cutLP d N ∧ cutLP d N ≤ DoublingMST.mstWeight d := by
  refine ⟨?_, (cutLP_mono d hd N Finset.univ (Finset.subset_univ _)).trans (claim_3_2 d hd).2⟩
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hcost : ∀ e ∈ pairsIn N, r ≤ DoublingMST.edgeCost d e := by
    intro e he
    induction e with
    | _ u v =>
      simp only [pairsIn, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at he
      rw [hcmk]
      exact (hsep u he.1.1 v he.1.2 he.2).le
  -- the feasible set is nonempty: x ≡ 1
  have hne : ({t : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsCutFeasible N x ∧
      t = ∑ e ∈ pairsIn N, DoublingMST.edgeCost d e * x e}).Nonempty := by
    refine ⟨_, fun _ => 1, ⟨fun _ => zero_le_one, fun A hAN hAne hAN' => ?_⟩, rfl⟩
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hbN, hbA⟩ : ∃ b ∈ N, b ∉ A := by
      by_contra h; push Not at h; exact hAN' (Finset.Subset.antisymm hAN h)
    have hmem : s(a, b) ∈ cutEdges N A := by
      unfold cutEdges
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨ha, Finset.mem_sdiff.mpr ⟨hbN, hbA⟩⟩, rfl⟩
    exact Finset.single_le_sum (f := fun _ : Sym2 (Fin n) => (1 : ℝ)) (fun _ _ => zero_le_one) hmem
  have hlow : (N.card : ℝ) / 2 * r ≤ cutLP d N := by
    refine le_csInf hne ?_
    rintro t ⟨x, hx, rfl⟩
    have htot := cut_feasible_total N hN x hx
    calc (N.card : ℝ) / 2 * r ≤ (∑ e ∈ pairsIn N, x e) * r :=
          mul_le_mul_of_nonneg_right htot hr
      _ = ∑ e ∈ pairsIn N, r * x e := by rw [Finset.sum_mul]; congr 1; ext e; ring
      _ ≤ ∑ e ∈ pairsIn N, DoublingMST.edgeCost d e * x e :=
          Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_right (hcost e he) (hx.1 e))
  linarith
