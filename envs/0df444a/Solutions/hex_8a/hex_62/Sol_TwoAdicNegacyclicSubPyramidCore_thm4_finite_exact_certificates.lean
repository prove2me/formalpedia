-- Prove2me | solution 1 for TwoAdicNegacyclicSubPyramidCore.thm4_finite_exact_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:58:18.560113+00:00
-- url     : https://prove2.me/submissions/0893e909-3d28-4c3e-a2dd-c54561a05d7f

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore

theorem solution :
    (2 * 5 * 4 - 4 = 36 ∧ 2 * 7 * 6 - 6 = 78 ∧ 2 * 9 * 8 - 8 = 136) ∧
    (closingFactor ((4 / Nat.gcd 4 6) * 7) = 0 ∧
     closingFactor ((3 / Nat.gcd 3 6) * 7) = 2 ∧
     closingFactor ((8 / Nat.gcd 8 12) * 13) = 0 ∧
     closingFactor ((6 / Nat.gcd 6 8) * 9) = 2) ∧
    (Nat.gcd 3 9 = 3 ∧ 2 * Nat.gcd 3 9 - 1 = 5 ∧
     Nat.gcd 6 9 = 3 ∧ 6 / Nat.gcd 6 9 = 2 ∧
     Nat.gcd 5 15 = 5 ∧ 2 * Nat.gcd 5 15 - 1 = 9) := by
  decide
