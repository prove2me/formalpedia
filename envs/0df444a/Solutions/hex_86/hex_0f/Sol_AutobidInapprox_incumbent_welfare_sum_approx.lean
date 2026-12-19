-- Prove2me | solution 1 for AutobidInapprox.incumbent_welfare_sum_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:40:36.299651+00:00
-- url     : https://prove2.me/submissions/1de55e16-5e73-49ef-aafb-ee677ccbb2ab

import Mathlib
import Theorems.hex_33.hex_5a.Thm_AutobidInapprox_incumbent_welfare_robust_approx

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {N S L E : Type} [Fintype N] [Fintype S] [Fintype E]
    (I : Instance N S) (ε β δ : ℝ) (edgeB incB : E → N) (c : E → L → N)
    (edgeItem incItem : E → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β * (1 + ε) < ε) (hM : 1 + β < I.M)
    (hM2 : β + (1 + ε) / I.M < 1) (hδ : 0 ≤ δ) (hMδ : (1 + β) * (1 + δ) < (1 + ε) * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    (1 - (ε + 2 * β) / (1 - β - (1 + ε) / I.M)) *
        ((Finset.univ.filter (fun e => ∃ σ, (1 - β) * I.M ≤ m (c e σ))).card : ℝ) ≤
        ∑ e, ∑ i, x i (incItem e) * I.val i (incItem e) ∧
      ∑ e, ∑ i, x i (incItem e) * I.val i (incItem e) ≤
        ((Finset.univ.filter (fun e => ∃ σ, 1 + δ < m (c e σ))).card : ℝ) +
          Fintype.card E * (1 - min 1 ((1 - β) ^ 2 * ((1 + ε) / (1 + β) - (1 + δ) / I.M)) +
            (1 + ε) / I.M) := by
  set W : E → ℝ := fun e => ∑ i, x i (incItem e) * I.val i (incItem e) with hW
  have key := fun e =>
    incumbent_welfare_robust_approx I ε β δ (edgeB e) (incB e) (c e) (edgeItem e) (incItem e)
      (hG e) hε hβ0 hβ hM hM2 hδ hMδ m x h
  have hMpos : 0 < I.M := by linarith
  have hq : 0 ≤ (1 + ε) / I.M := div_nonneg (by linarith) hMpos.le
  have hq1 : (1 + ε) / I.M ≤ 1 := by linarith
  -- values on an incumbent item lie in [0, 1]
  have hv : ∀ e i, 0 ≤ I.val i (incItem e) ∧ I.val i (incItem e) ≤ 1 := by
    intro e i
    by_cases hiE : i = edgeB e
    · rw [hiE, (hG e).val_edge_inc]; exact ⟨hq, hq1⟩
    by_cases hiB : i = incB e
    · rw [hiB, (hG e).val_inc_inc]; exact ⟨zero_le_one, le_rfl⟩
    rw [(hG e).val_other_inc i hiE hiB]; exact ⟨le_rfl, zero_le_one⟩
  have hW0 : ∀ e, 0 ≤ W e := fun e =>
    Finset.sum_nonneg (fun i _ => mul_nonneg (h.2.1 _ _).1 (hv e i).1)
  have hW1 : ∀ e, W e ≤ 1 := by
    intro e
    calc W e ≤ ∑ i, x i (incItem e) * 1 :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv e i).2 (h.2.1 _ _).1)
      _ = 1 := by simp only [mul_one]; exact h.2.2.2.1 _
  constructor
  · have h1 : ∑ e ∈ Finset.univ.filter (fun e => ∃ σ, (1 - β) * I.M ≤ m (c e σ)),
          (1 - (ε + 2 * β) / (1 - β - (1 + ε) / I.M)) ≤
        ∑ e ∈ Finset.univ.filter (fun e => ∃ σ, (1 - β) * I.M ≤ m (c e σ)), W e := by
      apply Finset.sum_le_sum
      intro e he
      exact (key e).1 (Finset.mem_filter.1 he).2
    have h2 : ∑ e ∈ Finset.univ.filter (fun e => ∃ σ, (1 - β) * I.M ≤ m (c e σ)), W e ≤
        ∑ e, W e :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => hW0 e)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  · set wl := 1 - min 1 ((1 - β) ^ 2 * ((1 + ε) / (1 + β) - (1 + δ) / I.M)) + (1 + ε) / I.M
      with hwl
    have hwl0 : 0 ≤ wl := by
      have := min_le_left 1 ((1 - β) ^ 2 * ((1 + ε) / (1 + β) - (1 + δ) / I.M))
      linarith
    have hb : ∀ e, W e ≤ (if ∃ σ, 1 + δ < m (c e σ) then 1 else 0) + wl := by
      intro e
      split_ifs with hP
      · linarith [hW1 e]
      · push Not at hP
        linarith [(key e).2 hP]
    calc ∑ e, W e ≤ ∑ e, ((if ∃ σ, 1 + δ < m (c e σ) then 1 else 0) + wl) :=
          Finset.sum_le_sum (fun e _ => hb e)
      _ = ((Finset.univ.filter (fun e => ∃ σ, 1 + δ < m (c e σ))).card : ℝ) +
          Fintype.card E * wl := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
            Finset.card_univ]
