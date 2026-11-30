-- Prove2me | solution 1 for RandOrderKnapGAP.Integral.sec_B_9_4
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-30T09:16:17.907283+00:00
-- url     : https://prove2.me/submissions/c9f9be3c-fe1a-4df2-9bd3-d7f41731b851

import Definitions.hex_78.hex_3c.Def_RandOrderKnapGAP_Integral_Constants
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open RandOrderKnapGAP.Integral

theorem solution :
    (∀ (n : ℕ) (ε : ℝ), ε ≤ 1 / 10 ^ 8 →
      (gammaStar : ℝ) - (Aconst : ℝ) / 10 ^ 10 - 1 / 10 ^ 8
        ≤ (gammaStar : ℝ) - (Aconst : ℝ) / ((max n (10 ^ 10) : ℕ) : ℝ) - ε) ∧
    (0.25644803923547484138 : ℝ) ≤ (gammaStar : ℝ) - (Aconst : ℝ) / 10 ^ 10 - 1 / 10 ^ 8 ∧
    (gammaStar : ℝ) - (Aconst : ℝ) / 10 ^ 10 - 1 / 10 ^ 8 < (0.25644803923547484139 : ℝ) ∧
    (0.2564 : ℝ) < (gammaStar : ℝ) - (Aconst : ℝ) / 10 ^ 10 - 1 / 10 ^ 8 := by
  constructor
  · intro n ε hε
    have hN : (10 : ℝ) ^ 10 ≤ (max n (10 ^ 10) : ℕ) := by
      exact_mod_cast le_max_right n (10 ^ 10)
    have hA : 0 ≤ (Aconst : ℝ) := by norm_num [Aconst]
    have hfrac := div_le_div_of_nonneg_left hA (by norm_num : (0 : ℝ) < 10 ^ 10) hN
    linarith
  · norm_num [gammaStar, Aconst]
