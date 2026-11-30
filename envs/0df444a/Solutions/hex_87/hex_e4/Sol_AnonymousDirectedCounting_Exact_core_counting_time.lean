-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.core_counting_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:11:43.011052+00:00
-- url     : https://prove2.me/submissions/23590483-6a4d-43ae-bb17-13cca7bbaf30

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Definitions.hex_b3.hex_23.Def_AnonymousDirectedCounting_Exact_LocalCost
import Theorems.hex_e2.hex_b2.Thm_AnonymousDirectedCounting_Exact_core_upper_bound
import Theorems.hex_0a.hex_0a.Thm_AnonymousDirectedCounting_Exact_core_polynomial_implementation

set_option autoImplicit false

open AnonymousDirectedCounting.Exact

theorem solution :
    (∀ (n : ℕ) (G : NetworkModel n), Admissible G →
      SimultaneousCountingAt coreProtocol G (2 * n - 1)) ∧
    HasPolynomialBinaryImplementation coreProtocol :=
  ⟨core_upper_bound, core_polynomial_implementation⟩
