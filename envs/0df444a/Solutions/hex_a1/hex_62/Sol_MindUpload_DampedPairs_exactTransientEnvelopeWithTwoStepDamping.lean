-- Prove2me | solution 1 for MindUpload.DampedPairs.exactTransientEnvelopeWithTwoStepDamping
-- status  : ACCEPTED   (prove)
-- author  : @YannFournier
-- created : 2026-12-14T11:05:15.795604+00:00
-- url     : https://prove2.me/submissions/38d0990c-1bf9-4951-8984-aafab2673a56

import Mathlib

def admissible (g r : ℝ) (x : ℕ → ℝ) : Prop :=
  x 0 = 1 ∧ (∀ n, 0 ≤ x n) ∧
    (∀ n, x (n+1) ≤ g * x n) ∧ (∀ n, x (n+2) ≤ r * x n)

def envelope (g r : ℝ) (n : ℕ) : ℝ :=
  r^(n/2) * (if n%2=0 then 1 else g)

theorem solution (g r : ℝ)
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hgg : r ≤ g*g) :
    (∀ x, admissible g r x → ∀ n, x n ≤ envelope g r n) ∧
      admissible g r (envelope g r) := by
  constructor
  · intro x hx n
    obtain ⟨h0, hnn, h1, h2⟩ := hx
    -- strong induction on n, by steps of two
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => simp [envelope, h0]
      | 1, _ =>
        have := h1 0
        simp [envelope, h0] at this ⊢
        linarith
      | k+2, ih =>
        have hk := ih k (by omega)
        have h := h2 k
        have hdiv : (k+2)/2 = k/2 + 1 := by omega
        have hmod : (k+2)%2 = k%2 := by omega
        simp only [envelope] at hk ⊢
        rw [hdiv, hmod, pow_succ]
        calc x (k+2) ≤ r * x k := h
          _ ≤ r * (r ^ (k/2) * (if k % 2 = 0 then 1 else g)) :=
              mul_le_mul_of_nonneg_left hk hr
          _ = r ^ (k/2) * r * (if k % 2 = 0 then 1 else g) := by ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [envelope]
    · intro n
      unfold envelope
      have : 0 ≤ r ^ (n/2) := pow_nonneg hr _
      split_ifs <;> positivity
    · intro n
      unfold envelope
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have h1 : (2*k+1)/2 = k := by omega
        have h2 : (2*k)/2 = k := by omega
        simp [h1, h2]
        nlinarith [pow_nonneg hr k]
      · have h1 : (2*k+1+1)/2 = k+1 := by omega
        have h2 : (2*k+1)/2 = k := by omega
        have h3 : (2*k+1+1)%2 = 0 := by omega
        have h4 : (2*k+1)%2 = 1 := by omega
        simp [h1, h2, h3, h4]
        have hp : 0 ≤ r ^ k := pow_nonneg hr k
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left hgg hp]
    · intro n
      unfold envelope
      have h1 : (n+2)/2 = n/2+1 := by omega
      have h2 : (n+2)%2 = n%2 := by omega
      rw [h1, h2, pow_succ]
      apply le_of_eq
      ring
