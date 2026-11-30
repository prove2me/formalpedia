-- Prove2me | solution 1 for FoundationsML.MultiClass.joint_feature_map_tensor_norm_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:06:44.147496+00:00
-- url     : https://prove2.me/submissions/31bafca2-e119-436a-a055-a203877eeb5a

import Mathlib

open Finset

theorem solution {D K : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y] (φ φ' : Fin D → ℝ)
    (Λ : Y → Fin K → ℝ) :
    -- the joint feature map `Ψ = Φ ⊗ Λ`, indexed by `Fin D × Fin K`
    let Ψ : (Fin D → ℝ) → Y → Fin D × Fin K → ℝ := fun u y p => u p.1 * Λ y p.2
    let R2 : ℝ := ∑ d, φ d ^ 2
    let S2 : ℝ := univ.sup' univ_nonempty fun y => ∑ k, Λ y k ^ 2
    -- Proposition 21: the inner product factorizes
    (∀ y y', ∑ p, Ψ φ y p * Ψ φ' y' p = (∑ d, φ d * φ' d) * ∑ k, Λ y k * Λ y' k) ∧
    -- corrected Proposition 24
    (∀ y y', ∑ p, (Ψ φ y p - Ψ φ y' p) ^ 2 = R2 * ∑ k, (Λ y k - Λ y' k) ^ 2) ∧
    (∀ y y', ∑ p, (Ψ φ y p - Ψ φ y' p) ^ 2 ≤ 4 * R2 * S2) ∧
    (∀ y y', 0 ≤ ∑ k, Λ y k * Λ y' k → ∑ p, (Ψ φ y p - Ψ φ y' p) ^ 2 ≤ 2 * R2 * S2) ∧
    -- Propositions 19 and 20: canonical label representation `Λ_c(y) = e_y`
    (∀ (w : Fin D × Fin K → ℝ) (k : Fin K),
      ∑ p, w p * (φ p.1 * (if p.2 = k then 1 else 0)) = ∑ d, w (d, k) * φ d) ∧
    (∀ k k' : Fin K, ∑ p : Fin D × Fin K,
      (φ p.1 * (if p.2 = k then 1 else 0) - φ p.1 * (if p.2 = k' then 1 else 0)) ^ 2 =
        if k = k' then 0 else 2 * R2) := by
  intro Ψ R2 S2
  have hfac : ∀ (a : Fin D → ℝ) (b : Fin K → ℝ), ∑ p : Fin D × Fin K, a p.1 * b p.2 =
      (∑ d, a d) * ∑ k, b k := by
    intro a b; rw [Fintype.sum_prod_type, sum_mul_sum]
  have h21 : ∀ y y', ∑ p, Ψ φ y p * Ψ φ' y' p = (∑ d, φ d * φ' d) * ∑ k, Λ y k * Λ y' k := by
    intro y y'
    rw [← hfac]; refine sum_congr rfl fun p _ => ?_; simp only [Ψ]; ring
  have h24 : ∀ y y', ∑ p, (Ψ φ y p - Ψ φ y' p) ^ 2 = R2 * ∑ k, (Λ y k - Λ y' k) ^ 2 := by
    intro y y'
    simp only [R2]; rw [← hfac]; refine sum_congr rfl fun p _ => ?_; simp only [Ψ]; ring
  have hR0 : 0 ≤ R2 := sum_nonneg fun d _ => sq_nonneg _
  have hS : ∀ y, ∑ k, Λ y k ^ 2 ≤ S2 := fun y => le_sup' (fun y => ∑ k, Λ y k ^ 2) (mem_univ y)
  have hexp : ∀ y y', ∑ k, (Λ y k - Λ y' k) ^ 2 =
      ∑ k, Λ y k ^ 2 + ∑ k, Λ y' k ^ 2 - 2 * ∑ k, Λ y k * Λ y' k := by
    intro y y'
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hcs : ∀ y y', -(∑ k, Λ y k * Λ y' k) ≤ (∑ k, Λ y k ^ 2 + ∑ k, Λ y' k ^ 2) / 2 := by
    intro y y'
    have : 0 ≤ ∑ k, (Λ y k + Λ y' k) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
    have e : ∑ k, (Λ y k + Λ y' k) ^ 2 =
        ∑ k, Λ y k ^ 2 + ∑ k, Λ y' k ^ 2 + 2 * ∑ k, Λ y k * Λ y' k := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    linarith
  refine ⟨h21, h24, fun y y' => ?_, fun y y' hpos => ?_, fun w k => ?_, fun k k' => ?_⟩
  · rw [h24, hexp]
    have := hcs y y'; have := hS y; have := hS y'
    have hb : ∑ k, Λ y k ^ 2 + ∑ k, Λ y' k ^ 2 - 2 * ∑ k, Λ y k * Λ y' k ≤ 4 * S2 := by linarith
    nlinarith
  · rw [h24, hexp]
    have := hS y; have := hS y'
    have hb : ∑ k, Λ y k ^ 2 + ∑ k, Λ y' k ^ 2 - 2 * ∑ k, Λ y k * Λ y' k ≤ 2 * S2 := by linarith
    nlinarith
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · have e : ∀ p : Fin D × Fin K,
        (φ p.1 * (if p.2 = k then 1 else 0) - φ p.1 * (if p.2 = k' then 1 else 0)) ^ 2 =
        φ p.1 ^ 2 * ((if p.2 = k then 1 else 0) - (if p.2 = k' then 1 else 0)) ^ 2 := fun p => by ring
    simp_rw [e]
    rw [show (∑ x : Fin D × Fin K, φ x.1 ^ 2 * ((if x.2 = k then (1 : ℝ) else 0) -
        if x.2 = k' then 1 else 0) ^ 2) = (∑ d, φ d ^ 2) * ∑ j : Fin K,
        ((if j = k then (1 : ℝ) else 0) - if j = k' then 1 else 0) ^ 2 from
      hfac (fun d => φ d ^ 2) (fun j => ((if j = k then (1 : ℝ) else 0) - if j = k' then 1 else 0) ^ 2)]
    by_cases hk : k = k'
    · subst hk; simp
    · rw [if_neg hk]
      have : ∑ j : Fin K, ((if j = k then (1 : ℝ) else 0) - (if j = k' then 1 else 0)) ^ 2 = 2 := by
        have e2 : ∀ j : Fin K, ((if j = k then (1 : ℝ) else 0) - (if j = k' then 1 else 0)) ^ 2 =
            (if j = k then 1 else 0) + (if j = k' then 1 else 0) := by
          intro j
          by_cases h1 : j = k <;> by_cases h2 : j = k'
          · exact absurd (h1.symm.trans h2) hk
          · rw [if_pos h1, if_neg h2]; norm_num
          · rw [if_neg h1, if_pos h2]; norm_num
          · rw [if_neg h1, if_neg h2]; norm_num
        simp_rw [e2]; rw [sum_add_distrib]; simp; norm_num
      rw [this]; simp only [R2]; ring
