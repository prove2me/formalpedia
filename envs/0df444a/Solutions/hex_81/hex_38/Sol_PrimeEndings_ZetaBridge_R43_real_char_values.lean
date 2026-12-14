-- Prove2me | solution 1 for PrimeEndings.ZetaBridge.R43_real_char_values
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T17:59:09.620778+00:00
-- url     : https://prove2.me/submissions/2bb25dd0-e08c-40ce-bf0a-2012205057f6

import Mathlib

set_option autoImplicit false

open Complex DirichletCharacter ArithmeticFunction

theorem solution (χ : DirichletCharacter ℂ 10) (h2 : χ ^ 2 = 1) (hne : χ ≠ 1) :
    χ 3 = -1 ∧ χ 7 = -1 ∧ χ 9 = 1 := by
  have h3sq : χ 3 * χ 3 = 1 := by
    have := congrArg (fun ψ : DirichletCharacter ℂ 10 => ψ 3) h2
    have h1 : (1 : DirichletCharacter ℂ 10) 3 = 1 := MulChar.one_apply (by decide)
    simpa [pow_two, MulChar.mul_apply, h1] using this
  have h9 : χ 9 = χ 3 * χ 3 := by
    rw [← map_mul]; rfl
  have h7 : χ 7 = χ 3 * χ 3 * χ 3 := by
    rw [← map_mul, ← map_mul]; rfl
  have h3 : χ 3 = 1 ∨ χ 3 = -1 := by
    have : (χ 3 - 1) * (χ 3 + 1) = 0 := by linear_combination h3sq
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  rcases h3 with h | h
  · exfalso
    apply hne
    ext a
    rw [MulChar.one_apply_coe]
    have h9' : χ 9 = 1 := by rw [h9, h]; norm_num
    have h7' : χ 7 = 1 := by rw [h7, h]; norm_num
    have h1 : χ 1 = 1 := map_one χ
    have key : ∀ b : ZMod 10, IsUnit b → χ b = 1 := by
      intro b hb
      have : b = 1 ∨ b = 3 ∨ b = 7 ∨ b = 9 := by
        revert b; decide
      rcases this with rfl | rfl | rfl | rfl
      · exact h1
      · exact h
      · exact h7'
      · exact h9'
    exact key a a.isUnit
  · refine ⟨h, ?_, ?_⟩
    · rw [h7, h3sq, h]; ring
    · rw [h9, h3sq]
