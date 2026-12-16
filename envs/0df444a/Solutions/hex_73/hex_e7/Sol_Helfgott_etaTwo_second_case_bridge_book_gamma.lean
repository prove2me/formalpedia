-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_bridge_book_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T01:56:47.906638+00:00
-- url     : https://prove2.me/submissions/d0e13145-3e52-482c-b80c-5e67202bac0b

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Theorems.hex_c1.hex_b0.Thm_Helfgott_etaTwo_second_case_bridge_core_book_gamma
import Theorems.hex_ab.hex_f4.Thm_Helfgott_etaTwo_second_case_bridge_ratio_book_gamma

open Real

open Helfgott

set_option maxHeartbeats 1000000 in
theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ 3 / 4 * z ^ (2 / 3 : ℝ))
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (3 / 4 * z ^ (2 / 3 : ℝ))))
    (hqT : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6)
    (hlow : 2 * (z ^ (1 / 3 : ℝ) / 6) *
        (1 - (z ^ (1 / 3 : ℝ) / 6) / (3 / 4 * z ^ (2 / 3 : ℝ))) ≤ |δ| * (q : ℝ) / 4) :
    ‖coordinatedExpSum etaTwo z α‖ ≤
      1.434 * ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) *
        (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) := by
  exact etaTwo_second_case_bridge_core_book_gamma z δ a q α hz happrox hq1 hcop hqQ hδ hqT
    (etaTwo_second_case_bridge_ratio_book_gamma z q hz hq1 hqT) hlow
