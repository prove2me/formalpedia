-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_typeII_a1_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T05:21:04.625366+00:00
-- url     : https://prove2.me/submissions/fe73a4e1-164b-42e2-8603-e8be47bf792d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book
import Theorems.hex_86.hex_1b.Thm_Helfgott_log_z_ge_15_6_book
import Theorems.hex_40.hex_94.Thm_Helfgott_typeII_a1_mainbound_book
import Theorems.hex_76.hex_cc.Thm_Helfgott_a1_numeric_book

open MeasureTheory
open Real
open scoped BigOperators Classical

theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hqa : z ^ (1 / 3 : ℝ) / 6 < (q : ℝ))
    (h16 : 16 * (q : ℝ) ≤ z / (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)) :
    ‖Helfgott.typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *
        ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by
  have hm := Helfgott.typeII_a1_mainbound_book z δ a q α hz happrox hq1 hcop hqQ hδ hqa h16
  have hL : 15.6 ≤ Real.log (z ^ (1 / 3 : ℝ)) := Helfgott.log_z_ge_15_6_book z hz
  have hn := Helfgott.a1_numeric_book hL
  have hscale : 0 ≤ ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by positivity
  have hn2 := mul_le_mul_of_nonneg_right hn hscale
  exact hm.trans hn2
