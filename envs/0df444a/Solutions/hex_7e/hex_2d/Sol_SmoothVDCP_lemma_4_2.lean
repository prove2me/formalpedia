-- Prove2me | solution 1 for SmoothVDCP.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @agupte
-- created : 2026-12-12T07:14:04.116861+00:00
-- url     : https://prove2.me/submissions/a0f0d41a-8eec-4220-8af5-31f02ed0e475

import Mathlib

theorem solution (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (s x : G) :
    let ψ : Bool × G → ℂ := fun by' => (1 / Real.sqrt 2 : ℂ) *
      ((if by' = (false, x) then 1 else 0) + (if by' = (true, x + s) then 1 else 0))
    let Ψ : Bool × AddChar G ℂ → ℂ := fun ba =>
      ∑ y : G, ψ (ba.1, y) * ((1 / Real.sqrt (Fintype.card G) : ℂ) * ba.2 y)
    ∀ a : AddChar G ℂ,
      (∑ b : Bool, ‖Ψ (b, a)‖ ^ 2) = 1 / (Fintype.card (AddChar G ℂ) : ℝ) ∧
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ b : Bool,
        Ψ (b, a) = (1 / Real.sqrt (Fintype.card (AddChar G ℂ)) : ℂ) * γ *
          ((1 / Real.sqrt 2 : ℂ) * (if b then a s else 1)) := by
  intro ψ Ψ a
  have hcard : Fintype.card (AddChar G ℂ) = Fintype.card G := AddChar.card_eq
  have hΨ0 : Ψ (false, a) = (1 / Real.sqrt 2 : ℂ) * ((1 / Real.sqrt (Fintype.card G) : ℂ) * a x) := by
    simp only [Ψ, ψ, Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, if_false, add_zero]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  have hΨ1 : Ψ (true, a) =
      (1 / Real.sqrt 2 : ℂ) * ((1 / Real.sqrt (Fintype.card G) : ℂ) * (a x * a s)) := by
    simp only [Ψ, ψ, Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, if_false, zero_add]
    rw [Finset.sum_eq_single (x + s)]
    · simp [AddChar.map_add_eq_mul]
    · intro y _ hy; simp [hy]
    · simp
  have hnx : ‖a x‖ = 1 := AddChar.norm_apply a x
  have hns : ‖a s‖ = 1 := AddChar.norm_apply a s
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h2 : ‖(1 / Real.sqrt 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
    rw [norm_div, norm_one]; congr 1; exact Complex.norm_of_nonneg (Real.sqrt_nonneg _)
  have hGn : ‖(1 / Real.sqrt (Fintype.card G) : ℂ)‖ = 1 / Real.sqrt (Fintype.card G) := by
    rw [norm_div, norm_one]; congr 1; exact Complex.norm_of_nonneg (Real.sqrt_nonneg _)
  refine ⟨?_, a x, hnx, ?_⟩
  · rw [Fintype.sum_bool, hΨ0, hΨ1]
    simp only [norm_mul, h2, hGn, hnx, hns, mul_one]
    rw [hcard, mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt hG.le]
    field_simp
    ring
  · intro b
    rw [hcard]
    cases b
    · rw [hΨ0]; simp only [Bool.false_eq_true, if_false]; ring
    · rw [hΨ1]; simp only [if_true]; ring
