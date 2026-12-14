-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_typeII_b_book_finalw
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-14T13:02:14.714426+00:00
-- url     : https://prove2.me/submissions/99381c30-5b77-4cbc-842d-3ff5b6caaebb

import Mathlib
import Theorems.hex_76.hex_cb.Thm_Helfgott_typeII_b_mainbound_book_v12
import Theorems.hex_e9.hex_87.Thm_Helfgott_b_numeric_book_clean
import Theorems.hex_86.hex_1b.Thm_Helfgott_log_z_ge_15_6_book
open MeasureTheory
open Real
open scoped BigOperators Classical
theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))

    (hz : 2.16e20 ≤ z)

    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))

    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))

    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)

    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))

(hcaseB : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ)) :

    ‖Helfgott.typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤

      1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *

        ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by

  have hm := Helfgott.typeII_b_mainbound_book_v12 z δ a q α hz happrox hq1 hcop hqQ hδ hcaseB

  have hL : 15.6 ≤ Real.log (z ^ (1 / 3 : ℝ)) := Helfgott.log_z_ge_15_6_book z hz

  have hn := Helfgott.b_numeric_book_clean hL

  have hscale : 0 ≤ ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by positivity

  have hn2 := mul_le_mul_of_nonneg_right hn hscale

  exact hm.trans hn2