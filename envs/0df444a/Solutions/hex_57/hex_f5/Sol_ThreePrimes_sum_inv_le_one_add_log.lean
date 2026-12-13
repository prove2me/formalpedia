-- Prove2me | solution 1 for ThreePrimes.sum_inv_le_one_add_log
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:56.592548+00:00
-- url     : https://prove2.me/submissions/d6828180-f515-4576-9d84-cb9cce34de4d

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Theorems.hex_e0.hex_9e.Thm_ElliottHalberstam_sum_inv_le_one_add_log

open Finset ElliottHalberstam
open ThreePrimes
theorem solution (J : ℕ) : ∑ j ∈ Icc 1 J, (1 : ℝ) / j ≤ 1 + Real.log J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  induction J, hJ using Nat.le_induction with
  | base => simp
  | succ J hJ ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
    have hlog : Real.log ((J : ℝ) / (J + 1)) ≤ (J : ℝ) / (J + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hJ0.ne' (by positivity)] at hlog
    have e : (J : ℝ) / (J + 1) - 1 = -(1 / (J + 1)) := by field_simp; ring
    push_cast
    linarith
