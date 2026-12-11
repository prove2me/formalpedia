-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_halmos_even_mult_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:40:37.708536+00:00
-- url     : https://prove2.me/submissions/8bdaf5ba-34c5-4bf2-a2ed-0673c33a300c

import Mathlib
import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ
open QuantumBirkhoffMSS
theorem solution (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (2 * a + 2 * b) * (2 * a + 2 * b) - 2 * (2 * (a * a) + 2 * (b * b)) := by
  nlinarith [mul_nonneg ha hb]
