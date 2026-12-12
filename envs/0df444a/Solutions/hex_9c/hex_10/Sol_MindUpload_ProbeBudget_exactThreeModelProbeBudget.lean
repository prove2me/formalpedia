-- Prove2me | solution 1 for MindUpload.ProbeBudget.exactThreeModelProbeBudget
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:22:17.382319+00:00
-- url     : https://prove2.me/submissions/58580e31-fadf-4f7a-8d18-b110e0093c8e

import Mathlib.Data.Nat.Basic

/-- Fill the first two bins up to capacity and assign the remainder to the third. -/
private theorem fitsThree (M A B C : ℕ) :
    (∃ a b c : ℕ, a ≤ A ∧ b ≤ B ∧ c ≤ C ∧ a + b + c = M) ↔ M ≤ A + B + C := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, h⟩
    omega
  · intro h
    let a := min A M
    let b := min B (M - a)
    exact ⟨a, b, M - a - b, Nat.min_le_left _ _, Nat.min_le_left _ _, by omega, by omega⟩

theorem solution (M A B C e s : ℕ) :
    let d := 2 * e + s + 1
    (∃ a b c : ℕ, a ≤ A ∧ b ≤ B ∧ c ≤ C ∧ a + b + c = M ∧
      ¬ (∃ l p q : ℕ, l ≤ s ∧ p ≤ e ∧ q ≤ e ∧ l + p + q = a + b) ∧
      ¬ (∃ l p q : ℕ, l ≤ s ∧ p ≤ e ∧ q ≤ e ∧ l + p + q = a + c) ∧
      ¬ (∃ l p q : ℕ, l ≤ s ∧ p ≤ e ∧ q ≤ e ∧ l + p + q = b + c)) ↔
      d ≤ M ∧ M ≤ min A (M - d) + min B (M - d) + min C (M - d) := by
  -- A pair can be confused exactly when its distance fits into budgets s, e, e.
  simp only [fitsThree]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hm, hab, hac, hbc⟩
    refine ⟨by omega, ?_⟩
    rw [← fitsThree]
    exact ⟨a, b, c, by omega, by omega, by omega, hm⟩
  · rintro ⟨hd, h⟩
    obtain ⟨a, b, c, ha, hb, hc, hm⟩ := (fitsThree _ _ _ _).mpr h
    exact ⟨a, b, c, by omega, by omega, by omega, hm, by omega, by omega, by omega⟩
