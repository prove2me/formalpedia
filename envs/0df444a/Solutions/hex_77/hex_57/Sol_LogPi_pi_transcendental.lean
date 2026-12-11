-- Prove2me | solution 1 for LogPi.pi_transcendental
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:21:50.078813+00:00
-- url     : https://prove2.me/submissions/748ba210-8219-470c-a59e-993016f0a643

import Mathlib
import Theorems.hex_af.hex_b7.Thm_Schanuel_lindemann_weierstrass

theorem solution : Transcendental ℚ Real.pi := by
  intro hpi
  -- `π`, hence `π * I`, is algebraic as a complex number
  have hpiC : IsAlgebraic ℚ ((Real.pi : ℝ) : ℂ) := by
    have h := hpi.algebraMap (A := ℂ)
    simpa using h
  have hI : IsAlgebraic ℚ Complex.I := by
    exact (Complex.isIntegral_rat_I).isAlgebraic
  have hpiI : IsAlgebraic ℚ ((Real.pi : ℂ) * Complex.I) := hpiC.mul hI
  have hne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have ha : ∀ i : Fin 2, IsAlgebraic ℚ ((![(Real.pi : ℂ) * Complex.I, 0] : Fin 2 → ℂ) i) := by
    intro i
    fin_cases i
    · simpa using hpiI
    · simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))
  have hinj : Function.Injective (![(Real.pi : ℂ) * Complex.I, 0] : Fin 2 → ℂ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hb : ∀ i : Fin 2, IsAlgebraic ℚ ((![1, 1] : Fin 2 → ℂ) i) := by
    intro i
    fin_cases i <;> simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
  have hb0 : ∃ i : Fin 2, (![1, 1] : Fin 2 → ℂ) i ≠ 0 := ⟨0, by simp⟩
  have h := Schanuel.lindemann_weierstrass 2 ![(Real.pi : ℂ) * Complex.I, 0] ![1, 1] ha hinj hb hb0
  apply h
  simp [Fin.sum_univ_two, Complex.exp_pi_mul_I]
