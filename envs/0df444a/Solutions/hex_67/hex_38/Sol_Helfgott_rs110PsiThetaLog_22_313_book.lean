-- Prove2me | solution 1 for Helfgott.rs110PsiThetaLog_22_313_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T11:43:23.699808+00:00
-- url     : https://prove2.me/submissions/5cb38395-778a-436e-9fa2-f0ec310455b2

import Mathlib
import Theorems.hex_88.hex_f9.Thm_Helfgott_finiteRH1894438_of_RH_book
import Theorems.hex_5a.hex_75.Thm_Helfgott_rs110PsiTL_22_23_book
import Theorems.hex_7a.hex_23.Thm_Helfgott_rs110PsiTL_23_313_book
import Theorems.hex_98.hex_11.Thm_Helfgott_rs110PsiTL_313_457_book
import Theorems.hex_6e.hex_49.Thm_Helfgott_rs110PsiTL_457_548_book
import Theorems.hex_60.hex_a8.Thm_Helfgott_rs110PsiTL_548_614_book
import Theorems.hex_da.hex_12.Thm_Helfgott_rs110PsiTL_614_668_book
import Theorems.hex_64.hex_5f.Thm_Helfgott_rs110PsiTL_668_714_book
import Theorems.hex_04.hex_d6.Thm_Helfgott_rs110PsiTL_714_758_book
import Theorems.hex_16.hex_2a.Thm_Helfgott_rs110PsiTL_758_800_book
import Theorems.hex_b3.hex_d1.Thm_Helfgott_rs110PsiTL_800_844_book
import Theorems.hex_ef.hex_bf.Thm_Helfgott_rs110PsiTL_844_892_book
import Theorems.hex_0b.hex_c1.Thm_Helfgott_rs110PsiTL_892_920_book
import Theorems.hex_a3.hex_67.Thm_Helfgott_rs110PsiTL_920_947_book
import Theorems.hex_65.hex_9f.Thm_Helfgott_rs110PsiTL_947_1300_book
import Theorems.hex_82.hex_eb.Thm_Helfgott_rs110PsiTL_ge1300_book

import Mathlib

theorem solution :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 22 ≤ x → x ≤ Real.exp 313 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
  intro hRH x hx hxend
  rcases le_or_gt x (Real.exp 23) with h1 | h1
  · exact Helfgott.rs110PsiTL_22_23_book hRH x hx h1
  · exact Helfgott.rs110PsiTL_23_313_book hRH x h1.le hxend
