-- Prove2me | solution 1 for FactorialHypergraph.primeCountingUpper_log4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:10:10.053855+00:00
-- url     : https://prove2.me/submissions/9b90c7ba-5979-4f77-b048-3cc365f8bee3

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Theorems.hex_b8.hex_e1.Thm_FactorialHypergraph_primeCountingUpper_const_of_theta_le

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.3863 * (y : ℝ) / Real.log y := by
  refine primeCountingUpper_const_of_theta_le (c := Real.log 4) ?_ ?_
  · have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [h4]
    have := Real.log_two_lt_d9
    linarith
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact Chebyshev.theta_le_log4_mul_x hx
end FactorialHypergraph
