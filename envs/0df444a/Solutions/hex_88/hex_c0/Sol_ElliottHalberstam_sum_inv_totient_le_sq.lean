-- Prove2me | solution 1 for ElliottHalberstam.sum_inv_totient_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:21:06.236615+00:00
-- url     : https://prove2.me/submissions/4c7bf9a2-6ffe-4887-a00e-fedfb85e8373

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm
import Theorems.hex_95.hex_17.Thm_ElliottHalberstam_sum_inv_totient_le
import Theorems.hex_9c.hex_33.Thm_ElliottHalberstam_natLog_add_one_le

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

theorem two_thirds_le_log_two : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : (Q : ℝ) ≤ x) :
    ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ ≤ 8 * Real.log x ^ 2 := by
  have hl2 := two_thirds_le_log_two
  have hL : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx.le
  have h1 := natLog_add_one_le hx hQ
  push_cast at h1
  have h2 : 1 + Real.log (Q : ℝ) ≤ (5 / 2) * Real.log x := by
    rcases Nat.eq_zero_or_pos Q with rfl | hpos
    · simp; linarith
    · have := Real.log_le_log (by exact_mod_cast hpos) hQ
      linarith
  have h3 : 0 ≤ 1 + Real.log (Q : ℝ) := by
    have := Real.log_natCast_nonneg Q; linarith
  calc ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹
      ≤ ((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q) := sum_inv_totient_le Q
    _ ≤ (3 * Real.log x) * ((5 / 2) * Real.log x) :=
        mul_le_mul h1 h2 h3 (by linarith)
    _ ≤ 8 * Real.log x ^ 2 := by nlinarith [sq_nonneg (Real.log x)]
