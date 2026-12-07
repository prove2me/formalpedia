-- Prove2me | solution 1 for TuzaStrongInduction.thm32_every_rational_above_alpha_star_contracts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:45:14.391634+00:00
-- url     : https://prove2.me/submissions/42ae9425-7b4f-49cb-a281-d70f2a3add16

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction
import Theorems.hex_33.hex_d2.Thm_TuzaStrongInduction_thm31_quadratic_completing_the_square

open TuzaStrongInduction in
theorem solution (p q : Int)
    (habove : (439 * q - 72 * p) * (439 * q - 72 * p) < D * q * q) :
    36 * p * p - 439 * p * q + 945 * q * q < 0 := by
  have hsq := thm31_quadratic_completing_the_square p q
  have hsym : (72 * p - 439 * q) * (72 * p - 439 * q) = (439 * q - 72 * p) * (439 * q - 72 * p) := by
    have hn : 72 * p - 439 * q = -(439 * q - 72 * p) := by omega
    rw [hn, Int.neg_mul_neg]
  have hlt : 144 * (36 * p * p - 439 * p * q + 945 * q * q) < 0 := by omega
  omega
