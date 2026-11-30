-- Prove2me | solution 1 for OAI.SevenEighths.HeathBrownIteration.exponent_error_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T23:02:12.566625+00:00
-- url     : https://prove2.me/submissions/fbde5578-5fca-4e96-be4a-3ef11552a2fe

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_2b.hex_a2.Def_OAI_NumberTheory_DirichletL_HeathBrownIteration
import Theorems.hex_1a.hex_05.Thm_OAI_SevenEighths_HeathBrownIteration_step_error_le
import Theorems.hex_b4.hex_68.Thm_OAI_SevenEighths_HeathBrownIteration_exponent_bounds

set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.HeathBrownIteration
noncomputable section
namespace OAI.SevenEighths.HeathBrownIteration
theorem _root_.solution (n : ℕ) :
    exponent n - 4 / 3 ≤ (2 / 3 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => norm_num [exponent]
  | succ n ih =>
    calc
      exponent (n + 1) - 4 / 3 ≤ (2 / 3 : ℝ) * (exponent n - 4 / 3) :=
        step_error_le (exponent_bounds n).1.le
      _ ≤ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2 / 3 : ℝ) ^ (n + 1 + 1) := by rw [pow_succ]; ring
end OAI.SevenEighths.HeathBrownIteration
