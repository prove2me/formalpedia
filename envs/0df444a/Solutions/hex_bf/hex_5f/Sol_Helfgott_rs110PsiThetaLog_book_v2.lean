-- Prove2me | solution 1 for Helfgott.rs110PsiThetaLog_book_v2
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T11:25:56.17887+00:00
-- url     : https://prove2.me/submissions/80dd0730-fee5-47d7-996f-787704fccd59

import Mathlib
import Theorems.hex_88.hex_f9.Thm_Helfgott_finiteRH1894438_of_RH_book
import Theorems.hex_67.hex_38.Thm_Helfgott_rs110PsiThetaLog_22_313_book
import Theorems.hex_2e.hex_2f.Thm_Helfgott_rs110PsiThetaLog_313_947_book
import Theorems.hex_fd.hex_45.Thm_Helfgott_rs110PsiThetaLog_ge947_book

theorem solution :
    ∀ x : ℝ, Real.exp 22 ≤ x →
      |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
        |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
  intro x hx
  have hRH : (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) := Helfgott.finiteRH1894438_of_RH_book
  rcases le_or_gt x (Real.exp 313) with h1 | h1
  · exact Helfgott.rs110PsiThetaLog_22_313_book hRH x hx h1
  · rcases le_or_gt x (Real.exp 947) with h2 | h2
    · exact Helfgott.rs110PsiThetaLog_313_947_book hRH x h1.le h2
    · exact Helfgott.rs110PsiThetaLog_ge947_book hRH x h2.le
