-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_typeI2_book_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T02:06:32.783074+00:00
-- url     : https://prove2.me/submissions/ab8fd0dd-9a5f-4e2e-a483-90181dca996e

import Mathlib
import Definitions.hex_2f.hex_b5.Def_BookI2WrapClean
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book

theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖Helfgott.typeI2 α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)
        (Nat.floor (z ^ (1 / 3 : ℝ) / 3) : ℝ)‖ ≤
      (0.031 * Real.log (z ^ (1 / 3 : ℝ)) ^ 2 + 3185.8 * Real.log (z ^ (1 / 3 : ℝ)) + 8455.3) *
        (z ^ (1 / 3 : ℝ)) ^ 2 := by
  have hRamare : TernaryGoldbach.RamareMoebius := Helfgott.ramare_moebius_book
  exact TernaryGoldbach.SecondBook.etaTwo_second_case_typeI2_clean
    hRamare z δ a q α hz happrox hq1 hcop hqQ hδ hcase
