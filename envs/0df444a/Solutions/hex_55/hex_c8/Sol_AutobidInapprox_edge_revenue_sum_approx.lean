-- Prove2me | solution 1 for AutobidInapprox.edge_revenue_sum_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:37:48.99262+00:00
-- url     : https://prove2.me/submissions/1b50e066-b9ba-4582-b9bf-4137b7dfd2c4

import Mathlib
import Theorems.hex_15.hex_39.Thm_AutobidInapprox_edge_price_approx

noncomputable section
open Classical

open AutobidInapprox in
theorem solution {N S L E : Type} [Fintype N] [Fintype S] [Fintype E]
    (I : Instance N S) (ε β δ : ℝ) (edgeB incB : E → N) (c : E → L → N)
    (edgeItem incItem : E → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hβ : β * (1 + ε) < ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    (1 - β) * ((Finset.univ.filter (fun e => ∃ σ, (1 - β) * I.M ≤ m (c e σ))).card : ℝ) ≤
        ∑ e, x (edgeB e) (edgeItem e) * I.highestOther m (edgeB e) (edgeItem e) ∧
      ∑ e, x (edgeB e) (edgeItem e) * I.highestOther m (edgeB e) (edgeItem e) ≤
        ((Finset.univ.filter (fun e => ∃ σ, 1 + δ < m (c e σ))).card : ℝ) +
          Fintype.card E * ((1 + δ) / I.M) := by
  set f : E → ℝ := fun e => x (edgeB e) (edgeItem e) * I.highestOther m (edgeB e) (edgeItem e)
    with hf
  have key := fun e =>
    edge_price_approx I ε β δ (edgeB e) (incB e) (c e) (edgeItem e) (incItem e) (hG e) hε hδ hβ
      m x h
  have hfnn : ∀ e, 0 ≤ f e := by
    intro e
    refine mul_nonneg (h.2.1 _ _).1 ?_
    unfold Instance.highestOther
    exact (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hMpos : ∀ e, 0 < I.M := fun e =>
    lt_of_lt_of_le zero_lt_one (le_trans (h.1 (edgeB e)).1 (h.1 (edgeB e)).2)
  constructor
  · -- lower bound
    have h1 : ∑ e ∈ Finset.univ.filter (fun e => ∃ σ, (1 - β) * I.M ≤ m (c e σ)), (1 - β) ≤
        ∑ e ∈ Finset.univ.filter (fun e => ∃ σ, (1 - β) * I.M ≤ m (c e σ)), f e := by
      apply Finset.sum_le_sum
      intro e he
      exact (key e).2.1 (Finset.mem_filter.1 he).2
    have h2 : ∑ e ∈ Finset.univ.filter (fun e => ∃ σ, (1 - β) * I.M ≤ m (c e σ)), f e ≤
        ∑ e, f e :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => hfnn e)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  · -- upper bound
    have hb : ∀ e, f e ≤ (if ∃ σ, 1 + δ < m (c e σ) then 1 else 0) + (1 + δ) / I.M := by
      intro e
      have hq : 0 ≤ (1 + δ) / I.M := div_nonneg (by linarith) (hMpos e).le
      split_ifs with hP
      · linarith [(key e).1]
      · push Not at hP
        linarith [(key e).2.2 hP]
    calc ∑ e, f e ≤ ∑ e, ((if ∃ σ, 1 + δ < m (c e σ) then 1 else 0) + (1 + δ) / I.M) :=
          Finset.sum_le_sum (fun e _ => hb e)
      _ = ((Finset.univ.filter (fun e => ∃ σ, 1 + δ < m (c e σ))).card : ℝ) +
          Fintype.card E * ((1 + δ) / I.M) := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
            Finset.card_univ]
