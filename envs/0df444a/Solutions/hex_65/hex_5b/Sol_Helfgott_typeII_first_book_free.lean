-- Prove2me | solution 1 for Helfgott.typeII_first_book_free
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T04:28:13.567482+00:00
-- url     : https://prove2.me/submissions/b535babb-9d6e-4b26-af76-90afdbc4a716

import Mathlib
import Definitions.hex_e0.hex_7a.Def_TGRZ_FCDefs
import Definitions.hex_eb.hex_fd.Def_TGRZ_Cxtbook
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
import Theorems.hex_6b.hex_43.Thm_Helfgott_typeII_first_book_free5

open MeasureTheory
open Real
open Helfgott
open scoped BigOperators Classical

theorem solution {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : ∃ k : ℤ, 2 * α = (a : ℝ) / (q : ℝ) + δ / (T ^ 3) + k)
    (hδQ : |δ / (T ^ 3)| ≤ 1 / ((q : ℝ) * (3 / 4 * T ^ 2)))
    (hqQ : (q : ℝ) ≤ 3 / 4 * T ^ 2) (hqT : (q : ℝ) ≤ T / 6) :
    ‖typeIIbook α (T ^ 3) (U1book T (delta0book δ * q)) (V1book T)‖ ≤
      T ^ 3 / √(delta0book δ * Nat.totient q) *
          (√(Cxtbook T (delta0book δ * q) * (Real.log (delta0book δ * q) + 0.002) +
              Real.log (4 * (delta0book δ * q)) / 2) *
            √(0.30214 * Real.log (delta0book δ * q) + 0.7468)) +
        3.2 * (T ^ 2 * √T) := by
  exact Helfgott.typeII_first_book_free5 hT hq1 hcop hα hδQ hqQ hqT
