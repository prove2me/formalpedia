-- Prove2me | solution 1 for MetricTSPSublinear.cutLP_cut_decomposition_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:54:14.603446+00:00
-- url     : https://prove2.me/submissions/f528a63f-9472-498f-9baa-6cd7be10a7b4

import Theorems.hex_3b.hex_1d.Thm_MetricTSPSublinear_cutLP_family_dual_lb
import Theorems.hex_d0.hex_3e.Thm_MetricTSPSublinear_cutLP_le_half_cycle

open MetricTSPSublinear in
theorem solution {n m k : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (A : Fin m → Finset (Fin n)) (lam : Fin m → ℝ)
    (hA : ∀ i, A i ⊆ S ∧ (A i).Nonempty ∧ A i ≠ S) (hlam : ∀ i, 0 ≤ lam i)
    (hdec : ∀ u ∈ S, ∀ v ∈ S,
      d u v = ∑ i ∈ Finset.univ.filter (fun i => u ∈ A i ∧ v ∉ A i ∨ v ∈ A i ∧ u ∉ A i), lam i)
    (f : Fin k → Fin n) (hf : ∀ v, v ∈ S ↔ ∃ j, f j = v)
    (hcross : ∀ i, (Finset.univ.filter (fun j => f j ∈ A i ∧ f (finRotate k j) ∉ A i ∨
      f (finRotate k j) ∈ A i ∧ f j ∉ A i)).card = 2) :
    cutLP d S = ∑ i, lam i := by
  classical
  apply le_antisymm
  · have h := cutLP_le_half_cycle d hd S k f hf
    have hfS : ∀ j, f j ∈ S := fun j => (hf _).mpr ⟨j, rfl⟩
    have htour : ∑ j, d (f j) (f (finRotate k j)) = 2 * ∑ i, lam i := by
      calc ∑ j, d (f j) (f (finRotate k j))
          = ∑ j, ∑ i, (if f j ∈ A i ∧ f (finRotate k j) ∉ A i ∨
              f (finRotate k j) ∈ A i ∧ f j ∉ A i then lam i else 0) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hdec _ (hfS j) _ (hfS _), Finset.sum_filter]
        _ = ∑ i, ∑ j, (if f j ∈ A i ∧ f (finRotate k j) ∉ A i ∨
              f (finRotate k j) ∈ A i ∧ f j ∉ A i then lam i else 0) := Finset.sum_comm
        _ = ∑ i, 2 * lam i := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, hcross i, nsmul_eq_mul]
            norm_num
        _ = 2 * ∑ i, lam i := by rw [Finset.mul_sum]
    rw [htour] at h
    linarith
  · exact cutLP_family_dual_lb d hd S A lam hA hlam
      (fun u hu v hv _ => (hdec u hu v hv).ge)
