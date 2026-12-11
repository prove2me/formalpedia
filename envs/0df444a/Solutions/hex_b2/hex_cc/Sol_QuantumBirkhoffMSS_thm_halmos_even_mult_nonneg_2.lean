-- Prove2me | solution 2 for QuantumBirkhoffMSS.thm_halmos_even_mult_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:41:25.442219+00:00
-- url     : https://prove2.me/submissions/a163aaca-91df-4db5-bc50-123f8980313b

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ
import Theorems.hex_c4.hex_eb.Thm_QuantumBirkhoffMSS_thm_halmos_even_mult_identity

open QuantumBirkhoffMSS

theorem solution (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (2 * a + 2 * b) * (2 * a + 2 * b) - 2 * (2 * (a * a) + 2 * (b * b)) := by
  rw [thm_halmos_even_mult_identity]
  exact Int.mul_nonneg (by decide) (Int.mul_nonneg ha hb)
