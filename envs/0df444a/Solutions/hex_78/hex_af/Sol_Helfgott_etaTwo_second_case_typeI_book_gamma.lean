-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_typeI_book_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T01:57:40.92742+00:00
-- url     : https://prove2.me/submissions/213b19fa-03c8-4b0b-bc93-1d1fe9c58406

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Theorems.hex_b6.hex_16.Thm_Helfgott_etaTwo_second_case_typeI1_book_gamma
import Theorems.hex_58.hex_fb.Thm_Helfgott_etaTwo_second_case_typeI2_book_gamma

open Real

open Helfgott

set_option maxHeartbeats 400000 in
theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖typeILog α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)‖ +
        ‖typeI2 α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)
          (Nat.floor (z ^ (1 / 3 : ℝ) / 3) : ℝ)‖ ≤
      (0.0717 * Real.log (z ^ (1 / 3 : ℝ)) ^ 2 + 3199.9 * Real.log (z ^ (1 / 3 : ℝ)) + 8471.0) *
        (z ^ (1 / 3 : ℝ)) ^ 2 := by
  have h1 := etaTwo_second_case_typeI1_book_gamma z δ a q α hz happrox hq1 hcop hqQ hδ hcase
  have h2 := etaTwo_second_case_typeI2_book_gamma z δ a q α hz happrox hq1 hcop hqQ hδ hcase
  have hT2 : (0 : ℝ) ≤ (z ^ (1 / 3 : ℝ)) ^ 2 := sq_nonneg _
  linarith
