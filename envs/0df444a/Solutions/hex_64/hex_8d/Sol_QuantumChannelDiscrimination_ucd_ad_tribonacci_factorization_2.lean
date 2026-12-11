-- Prove2me | solution 2 for QuantumChannelDiscrimination.ucd_ad_tribonacci_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:12:32.553839+00:00
-- url     : https://prove2.me/submissions/a413ce9b-5e6b-4b96-a34b-055e4bfe2b33

import Mathlib.Tactic
import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (a D : Int) (ha0 : 0 ≤ a) (haD : a ≤ D) :
    (D * D) * (D * D) - (a * a) * (a * a + 2 * (a * D) + 2 * (D * D)) =
      (D + a) * (D * (D * D) - a * (D * D) - (a * a) * D - a * (a * a)) ∧
    a * a ≤ a * D := by
  constructor
  · ring
  · exact Int.mul_le_mul_of_nonneg_left haD ha0
