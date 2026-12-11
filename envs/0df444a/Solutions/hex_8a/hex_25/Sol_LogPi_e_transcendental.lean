-- Prove2me | solution 1 for LogPi.e_transcendental
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:21:49.519088+00:00
-- url     : https://prove2.me/submissions/ba487293-95fb-42fb-8501-418ea661c08b

import Mathlib
import Theorems.hex_af.hex_b7.Thm_Schanuel_lindemann_weierstrass

theorem solution : Transcendental ℚ (Real.exp 1) := by
  intro hexp
  -- transfer algebraicity of `Real.exp 1` to the complex number `Complex.exp 1`
  have hexpC : IsAlgebraic ℚ (Complex.exp 1) := by
    have h := hexp.algebraMap (A := ℂ)
    simpa using h
  have ha : ∀ i : Fin 2, IsAlgebraic ℚ ((![1, 0] : Fin 2 → ℂ) i) := by
    intro i
    fin_cases i
    · simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
    · simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))
  have hinj : Function.Injective (![1, 0] : Fin 2 → ℂ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hb : ∀ i : Fin 2, IsAlgebraic ℚ ((![1, -Complex.exp 1] : Fin 2 → ℂ) i) := by
    intro i
    fin_cases i
    · simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
    · simpa using hexpC.neg
  have hb0 : ∃ i : Fin 2, (![1, -Complex.exp 1] : Fin 2 → ℂ) i ≠ 0 := ⟨0, by simp⟩
  have h := Schanuel.lindemann_weierstrass 2 ![1, 0] ![1, -Complex.exp 1] ha hinj hb hb0
  apply h
  simp [Fin.sum_univ_two]
