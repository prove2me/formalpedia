-- Prove2me | solution 1 for PauliWeylQuantumRicci.k4_Lu1_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:14:46.300343+00:00
-- url     : https://prove2.me/submissions/12d769f5-dd5b-4601-8e47-f3faf7892a80

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2
import Theorems.hex_b3.hex_84.Thm_PauliWeylQuantumRicci_int_sq_nonneg

open PauliWeylQuantumRicci

theorem solution (p q : Int) (hq : 0 < q) :
    0 < 15 * p * p - 14 * p * q + 7 * q * q := by
  have hsq : 15 * (15 * p * p - 14 * p * q + 7 * q * q) =
             (15 * p - 7 * q) * (15 * p - 7 * q) + 56 * (q * q) := by grind
  have s1 := int_sq_nonneg (15 * p - 7 * q)
  have s2 : 0 < q * q := Int.mul_pos hq hq
  omega
