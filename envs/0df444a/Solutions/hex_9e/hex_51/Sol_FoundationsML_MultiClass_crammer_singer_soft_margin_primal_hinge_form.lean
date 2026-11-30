-- Prove2me | solution 1 for FoundationsML.MultiClass.crammer_singer_soft_margin_primal_hinge_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:41:16.924469+00:00
-- url     : https://prove2.me/submissions/5a25cb14-0786-476f-b95d-12cdf9f56805

import Mathlib

open Finset in
theorem solution {n k m : ℕ} (x : Fin m → Fin n → ℝ) (y : Fin m → Fin k) (β : ℝ) (hβ : 0 < β) :
    let score : (Fin k → Fin n → ℝ) → Fin k → (Fin n → ℝ) → ℝ := fun M r v => ∑ j, M r j * v j
    let loss : (Fin k → Fin n → ℝ) → Fin m → ℝ := fun M i =>
      (univ.sup' ⟨y i, mem_univ _⟩ fun r => score M r (x i) + 1 - (if y i = r then 1 else 0)) -
        score M (y i) (x i)
    let feasible : (Fin k → Fin n → ℝ) → (Fin m → ℝ) → Prop := fun M ξ =>
      ∀ i r, score M (y i) (x i) + (if y i = r then 1 else 0) - score M r (x i) ≥ 1 - ξ i
    let obj : (Fin k → Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun M ξ =>
      1 / 2 * β * (∑ r, ∑ j, M r j ^ 2) + ∑ i, ξ i
    let J : (Fin k → Fin n → ℝ) → ℝ := fun M => 1 / 2 * β * (∑ r, ∑ j, M r j ^ 2) + ∑ i, loss M i
    (∀ M ξ, feasible M ξ ↔ ∀ i, loss M i ≤ ξ i) ∧
    (∀ M ξ, feasible M ξ → ∀ i, 0 ≤ ξ i) ∧
    (∀ M i, score M (y i) (x i) + (if y i = y i then 1 else 0) - score M (y i) (x i) = 1) ∧
    (∀ M ξ, ((feasible M ξ ∧ ∀ M' ξ', feasible M' ξ' → obj M ξ ≤ obj M' ξ') ↔
      ((∀ M', J M ≤ J M') ∧ ∀ i, ξ i = loss M i))) := by
  intro score loss feasible obj J
  have hfeas : ∀ M ξ, feasible M ξ ↔ ∀ i, loss M i ≤ ξ i := by
    intro M ξ
    constructor
    · intro h i
      simp only [loss]
      have : (univ.sup' ⟨y i, mem_univ _⟩ fun r => score M r (x i) + 1 - (if y i = r then 1 else 0))
          ≤ score M (y i) (x i) + ξ i := by
        apply sup'_le; intro r _; have := h i r; linarith
      linarith
    · intro h i r
      have h1 := le_sup' (s := univ) (fun r => score M r (x i) + 1 - (if y i = r then 1 else 0))
        (mem_univ r)
      have := h i
      simp only [loss] at this
      linarith
  have hlossnn : ∀ M i, 0 ≤ loss M i := by
    intro M i
    simp only [loss]
    have := le_sup' (s := univ) (fun r => score M r (x i) + 1 - (if y i = r then 1 else 0))
      (mem_univ (y i))
    simp only [if_true] at this
    linarith
  have hnn : ∀ M ξ, feasible M ξ → ∀ i, 0 ≤ ξ i := fun M ξ h i =>
    (hlossnn M i).trans ((hfeas M ξ).1 h i)
  refine ⟨hfeas, hnn, fun M i => by simp, ?_⟩
  intro M ξ
  have hJ : ∀ M', J M' = obj M' (loss M') := fun M' => rfl
  have hfl : ∀ M', feasible M' (loss M') := fun M' => (hfeas M' _).2 fun i => le_rfl
  constructor
  · rintro ⟨hf, hopt⟩
    have hle := (hfeas M ξ).1 hf
    have h1 := hopt M (loss M) (hfl M)
    simp only [obj] at h1
    have hsum : ∑ i, (ξ i - loss M i) = 0 := by
      have : ∑ i, (ξ i - loss M i) ≤ 0 := by rw [sum_sub_distrib]; linarith
      exact le_antisymm this (sum_nonneg fun i _ => by linarith [hle i])
    have hz := (sum_eq_zero_iff_of_nonneg fun i _ => by linarith [hle i]).1 hsum
    have heq : ∀ i, ξ i = loss M i := fun i => by linarith [hz i (mem_univ i)]
    refine ⟨fun M' => ?_, heq⟩
    have h2 := hopt M' (loss M') (hfl M')
    rw [hJ, hJ]
    have : obj M ξ = obj M (loss M) := by
      simp only [obj]; congr 1; exact sum_congr rfl fun i _ => heq i
    linarith
  · rintro ⟨hmin, heq⟩
    have hξ : ξ = loss M := funext heq
    subst hξ
    refine ⟨hfl M, fun M' ξ' hf' => ?_⟩
    have h1 := hmin M'
    have h2 := (hfeas M' ξ').1 hf'
    rw [hJ, hJ] at h1
    simp only [obj] at h1 ⊢
    have : ∑ i, loss M' i ≤ ∑ i, ξ' i := sum_le_sum fun i _ => h2 i
    linarith
