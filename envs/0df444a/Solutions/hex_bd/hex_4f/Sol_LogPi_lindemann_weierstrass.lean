-- Prove2me | solution 1 for LogPi.lindemann_weierstrass
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:21:48.991372+00:00
-- url     : https://prove2.me/submissions/6f2880a0-161c-4554-b113-ec04683ff5cd

import Mathlib
import Theorems.hex_af.hex_b7.Thm_Schanuel_lindemann_weierstrass

theorem solution : ∀ α : ℂ, IsAlgebraic ℚ α → α ≠ 0 → Transcendental ℚ (Complex.exp α) := by
  intro α hα hα0 hexp
  have ha : ∀ i : Fin 2, IsAlgebraic ℚ ((![α, 0] : Fin 2 → ℂ) i) := by
    intro i
    fin_cases i
    · simpa using hα
    · simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))
  have hinj : Function.Injective (![α, 0] : Fin 2 → ℂ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hb : ∀ i : Fin 2, IsAlgebraic ℚ ((![1, -Complex.exp α] : Fin 2 → ℂ) i) := by
    intro i
    fin_cases i
    · simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
    · simpa using hexp.neg
  have hb0 : ∃ i : Fin 2, (![1, -Complex.exp α] : Fin 2 → ℂ) i ≠ 0 := ⟨0, by simp⟩
  have h := Schanuel.lindemann_weierstrass 2 ![α, 0] ![1, -Complex.exp α] ha hinj hb hb0
  apply h
  simp [Fin.sum_univ_two]
