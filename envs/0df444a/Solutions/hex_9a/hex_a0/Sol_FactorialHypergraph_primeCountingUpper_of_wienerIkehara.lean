-- Prove2me | solution 1 for FactorialHypergraph.primeCountingUpper_of_wienerIkehara
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:54:59.655355+00:00
-- url     : https://prove2.me/submissions/fb2836cc-0210-4c77-8c26-8b7e2e06b823

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Theorems.hex_cd.hex_d7.Thm_FactorialHypergraph_primeCountingUpper_of_theta_le
import Theorems.hex_89.hex_13.Thm_FactorialHypergraph_theta_le_of_pnt_psi
import Theorems.hex_89.hex_5d.Thm_FactorialHypergraph_psi_div_tendsto_one_of_wienerIkehara

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution (hWI : WienerIkeharaTheorem) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y :=
  primeCountingUpper_of_theta_le (by norm_num)
    (theta_le_of_pnt_psi (psi_div_tendsto_one_of_wienerIkehara hWI))
end FactorialHypergraph
