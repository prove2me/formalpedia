-- Prove2me | solution 1 for MetricTSPSublinear.shortening_restriction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:14:58.558302+00:00
-- url     : https://prove2.me/submissions/453659cf-a294-440a-9d35-b654d9089a16

import Mathlib

theorem solution {ι : Type} [DecidableEq ι] (E H1 H2 : Finset ι) (h12 : H1 ⊆ H2) (h2E : H2 ⊆ E)
    (wT w0 : ι → ℝ) (hle : ∀ e ∈ E, w0 e ≤ wT e) (D : ℝ)
    (hD : ∑ e ∈ E, wT e - ∑ e ∈ E, w0 e ≤ 2 * D) :
    ∑ e ∈ H2, wT e - 2 * D ≤ ∑ e ∈ H2, w0 e ∧ ∑ e ∈ H2, w0 e ≤ ∑ e ∈ H2, wT e ∧
    ∑ e ∈ H2, w0 e - ∑ e ∈ H1, w0 e ≤ ∑ e ∈ H2, wT e - ∑ e ∈ H1, wT e := by
  have hsub : ∀ A B : Finset ι, A ⊆ B → B ⊆ E →
      ∑ e ∈ A, (wT e - w0 e) ≤ ∑ e ∈ B, (wT e - w0 e) := fun A B hAB hBE =>
    Finset.sum_le_sum_of_subset_of_nonneg hAB (fun e he _ => by linarith [hle e (hBE he)])
  have h2 := hsub H2 E h2E le_rfl
  have h0 : 0 ≤ ∑ e ∈ H2, (wT e - w0 e) :=
    Finset.sum_nonneg fun e he => by linarith [hle e (h2E he)]
  have hd : ∑ e ∈ H2 \ H1, w0 e ≤ ∑ e ∈ H2 \ H1, wT e :=
    Finset.sum_le_sum fun e he => hle e (h2E (Finset.mem_sdiff.1 he).1)
  simp only [Finset.sum_sub_distrib] at h2 h0
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← Finset.sum_sdiff h12 (f := w0), ← Finset.sum_sdiff h12 (f := wT)]
  linarith
