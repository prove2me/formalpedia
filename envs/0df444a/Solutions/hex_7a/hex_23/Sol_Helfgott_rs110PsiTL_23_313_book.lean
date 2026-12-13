-- Prove2me | solution 1 for Helfgott.rs110PsiTL_23_313_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T12:37:10.386133+00:00
-- url     : https://prove2.me/submissions/850f0dd7-1cca-4482-a0ed-6dc60cc5913c

import Mathlib
import Theorems.hex_e1.hex_7f.Thm_Helfgott_rs110PsiTL_23_383_book
import Theorems.hex_64.hex_9b.Thm_Helfgott_rs110PsiTL_383_170_book
import Theorems.hex_e9.hex_87.Thm_Helfgott_rs110PsiTL_170_313_book

theorem solution :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 23 ≤ x → x ≤ Real.exp 313 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
  intro hRH x hx hxhi
  rcases le_or_gt x (Real.exp 38.3) with h1 | h1
  · exact Helfgott.rs110PsiTL_23_383_book hRH x hx h1
  · rcases le_or_gt x (Real.exp 170) with h2 | h2
    · exact Helfgott.rs110PsiTL_383_170_book hRH x h1.le h2
    · exact Helfgott.rs110PsiTL_170_313_book hRH x h2.le hxhi
