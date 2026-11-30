-- Prove2me | solution 1 for LefebvreVariations.maxent_majorization_lp_le_three
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T00:05:42.90147+00:00
-- url     : https://prove2.me/submissions/39a6fef0-9e73-44dd-8803-b0a169701ebf

import Mathlib

open Finset

theorem solution {d : ℕ} (hd : d ≤ 3) (lam β : Fin d → ℝ)
    (hlam : Antitone lam) (hlam0 : ∀ i, 0 ≤ lam i)
    (hβ : Monotone β) (hβ0 : ∀ i, 0 ≤ β i) :
    (lam ∈ {θ : Fin d → ℝ | (∀ i, 0 ≤ θ i) ∧ Antitone θ ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ d - 1 →
          ∑ i ∈ univ.filter (fun i : Fin d => i.val < t), θ i ≤
            ∑ i ∈ univ.filter (fun i : Fin d => i.val < t), lam i) ∧
        ∑ i, θ i = ∑ i, lam i} ∧
      ∀ θ ∈ {θ : Fin d → ℝ | (∀ i, 0 ≤ θ i) ∧ Antitone θ ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ d - 1 →
          ∑ i ∈ univ.filter (fun i : Fin d => i.val < t), θ i ≤
            ∑ i ∈ univ.filter (fun i : Fin d => i.val < t), lam i) ∧
        ∑ i, θ i = ∑ i, lam i},
        ∑ i, lam i * β i ≤ ∑ i, θ i * β i) ∧
    (β ∈ {θ : Fin d → ℝ | (∀ i, 0 ≤ θ i) ∧ Monotone θ ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ d - 1 →
          ∑ i ∈ univ.filter (fun i : Fin d => t ≤ i.val), θ i ≤
            ∑ i ∈ univ.filter (fun i : Fin d => t ≤ i.val), β i) ∧
        ∑ i, θ i = ∑ i, β i} ∧
      ∀ θ ∈ {θ : Fin d → ℝ | (∀ i, 0 ≤ θ i) ∧ Monotone θ ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ d - 1 →
          ∑ i ∈ univ.filter (fun i : Fin d => t ≤ i.val), θ i ≤
            ∑ i ∈ univ.filter (fun i : Fin d => t ≤ i.val), β i) ∧
        ∑ i, θ i = ∑ i, β i},
        ∑ i, β i * lam i ≤ ∑ i, θ i * lam i) := by
  refine ⟨⟨⟨hlam0, hlam, fun _ _ _ => le_rfl, rfl⟩, ?_⟩, ⟨⟨hβ0, hβ, fun _ _ _ => le_rfl, rfl⟩, ?_⟩⟩
  · rintro θ ⟨-, -, hp, hs⟩
    interval_cases d
    · simp
    · simp at hs ⊢; rw [hs]
    · have h1 := hp 1 le_rfl (by norm_num)
      have b01 := hβ (show (0 : Fin 2) ≤ 1 by decide)
      simp [Finset.sum_filter, Fin.sum_univ_succ] at h1 hs b01 ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 b01), congrArg (· * β 1) hs]
    · have h1 := hp 1 le_rfl (by norm_num)
      have h2 := hp 2 (by norm_num) (by norm_num)
      have b01 := hβ (show (0 : Fin 3) ≤ 1 by decide)
      have b12 := hβ (show (1 : Fin 3) ≤ 2 by decide)
      simp [Finset.sum_filter, Fin.sum_univ_succ] at h1 h2 hs b01 b12 ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 b01),
        mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 b12), congrArg (· * β 2) hs]
  · rintro θ ⟨-, -, hp, hs⟩
    interval_cases d
    · simp
    · simp at hs ⊢; rw [hs]
    · have h1 := hp 1 le_rfl (by norm_num)
      have l01 := hlam (show (0 : Fin 2) ≤ 1 by decide)
      simp [Finset.sum_filter, Fin.sum_univ_succ] at h1 hs l01 ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 l01), congrArg (· * lam 0) hs]
    · have h1 := hp 1 le_rfl (by norm_num)
      have h2 := hp 2 (by norm_num) (by norm_num)
      have l01 := hlam (show (0 : Fin 3) ≤ 1 by decide)
      have l12 := hlam (show (1 : Fin 3) ≤ 2 by decide)
      simp [Finset.sum_filter, Fin.sum_univ_succ] at h1 h2 hs l01 l12 ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 l01),
        mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 l12), congrArg (· * lam 0) hs]
