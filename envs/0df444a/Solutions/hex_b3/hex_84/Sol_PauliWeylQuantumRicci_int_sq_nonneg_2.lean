-- Prove2me | solution 2 for PauliWeylQuantumRicci.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:21:38.786603+00:00
-- url     : https://prove2.me/submissions/ef9b7798-5c09-472b-871b-465cec19d636

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega
