-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_27_arity_six_det
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:46:55.773451+00:00
-- url     : https://prove2.me/submissions/18f020d2-eee8-45ca-b48b-c6886491172a

import Mathlib

theorem solution (ρ₁ ρ₂ ρ₃ κ : ℂ) :
    let h : Bool → Bool → Bool → ℂ := fun t₁ t₂ t₃ =>
      (if t₁ then ρ₁ else 1) * (if t₂ then ρ₂ else 1) * (if t₃ then ρ₃ else 1) *
        (if 2 ≤ (if t₁ then 1 else 0) + (if t₂ then 1 else 0) + (if t₃ then 1 else 0) then κ else 1)
    let H₁ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
      !![h false false false - s * h true false false, h false false true - s * h true false true;
         h false true false - s * h true true false, h false true true - s * h true true true]
    let H₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
      !![h false false false - s * h false true false, h false false true - s * h false true true;
         h true false false - s * h true true false, h true false true - s * h true true true]
    let H₃ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
      !![h false false false - s * h false false true, h false true false - s * h false true true;
         h true false false - s * h true false true, h true true false - s * h true true true]
    (h false false false = 1 ∧ h true false false = ρ₁ ∧ h false true false = ρ₂ ∧
      h false false true = ρ₃ ∧ h true true false = κ * ρ₁ * ρ₂ ∧ h true false true = κ * ρ₁ * ρ₃ ∧
      h false true true = κ * ρ₂ * ρ₃ ∧ h true true true = κ * ρ₁ * ρ₂ * ρ₃) ∧
    (∀ s : ℂ, (H₁ s).det = ρ₂ * ρ₃ * (κ - 1) * (1 - κ * s ^ 2 * ρ₁ ^ 2)) ∧
    (∀ s : ℂ, (H₂ s).det = ρ₁ * ρ₃ * (κ - 1) * (1 - κ * s ^ 2 * ρ₂ ^ 2)) ∧
    (∀ s : ℂ, (H₃ s).det = ρ₁ * ρ₂ * (κ - 1) * (1 - κ * s ^ 2 * ρ₃ ^ 2)) ∧
    (∀ N : ℕ, Odd N → 3 ≤ N → ρ₁ ≠ 0 → ρ₂ ≠ 0 → ρ₃ ≠ 0 →
      (∀ s : ℂ, s ^ N = 1 → (H₁ s).det = 0) → κ = 1) := by
  intro h H₁ H₂ H₃
  have hv : h false false false = 1 ∧ h true false false = ρ₁ ∧ h false true false = ρ₂ ∧
      h false false true = ρ₃ ∧ h true true false = κ * ρ₁ * ρ₂ ∧ h true false true = κ * ρ₁ * ρ₃ ∧
      h false true true = κ * ρ₂ * ρ₃ ∧ h true true true = κ * ρ₁ * ρ₂ * ρ₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h] <;> ring
  obtain ⟨v0, v1, v2, v3, v12, v13, v23, v123⟩ := hv
  have d1 : ∀ s : ℂ, (H₁ s).det = ρ₂ * ρ₃ * (κ - 1) * (1 - κ * s ^ 2 * ρ₁ ^ 2) := by
    intro s
    simp only [H₁, Matrix.det_fin_two_of, v0, v1, v2, v3, v12, v13, v23, v123]
    ring
  refine ⟨⟨v0, v1, v2, v3, v12, v13, v23, v123⟩, d1, ?_, ?_, ?_⟩
  · intro s
    simp only [H₂, Matrix.det_fin_two_of, v0, v1, v2, v3, v12, v13, v23, v123]
    ring
  · intro s
    simp only [H₃, Matrix.det_fin_two_of, v0, v1, v2, v3, v12, v13, v23, v123]
    ring
  · intro N hN hN3 h1 h2 h3 hdet
    by_contra hκ
    have hk : κ - 1 ≠ 0 := sub_ne_zero.2 hκ
    have hfac : ∀ s : ℂ, s ^ N = 1 → 1 - κ * s ^ 2 * ρ₁ ^ 2 = 0 := by
      intro s hs
      have := hdet s hs
      rw [d1] at this
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' (mul_ne_zero (mul_ne_zero h2 h3) hk)
      · exact h'
    have hN0 : N ≠ 0 := by omega
    have hζ := Complex.isPrimitiveRoot_exp N hN0
    set ζ := Complex.exp (2 * Real.pi * Complex.I / N)
    have e1 := hfac 1 (one_pow N)
    have e2 := hfac ζ hζ.pow_eq_one
    have hsq : ζ ^ 2 = 1 := by
      have hk1 : κ * ρ₁ ^ 2 = 1 := by linear_combination -e1
      have : κ * ρ₁ ^ 2 * (ζ ^ 2 - 1) = 0 := by linear_combination -e2 + e1
      rw [hk1, one_mul] at this
      linear_combination this
    have hdvd : N ∣ 2 := hζ.dvd_of_pow_eq_one 2 hsq
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
