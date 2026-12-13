-- Prove2me | solution 1 for ElliottHalberstam.inv_totient_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:20:19.58835+00:00
-- url     : https://prove2.me/submissions/efa02f18-be74-4b43-b2f1-ff299eee6224

import Mathlib
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Theorems.hex_9a.hex_30.Thm_ElliottHalberstam_le_totient_mul

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

theorem two_thirds_le_log_two : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {q : ℕ} (hq : 1 ≤ q) : ((q.totient : ℝ))⁻¹ ≤ 3 / √(q : ℝ) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hs0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hl2 := two_thirds_le_log_two
  have h1 : (Nat.log 2 q : ℝ) * Real.log 2 ≤ Real.log q := by
    have hpow : (2 : ℝ) ^ Nat.log 2 q ≤ q := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : q ≠ 0)
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at this
  have h2 : Real.log q ≤ 2 * √(q : ℝ) - 2 := by
    have h := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt hq0.le] at h
    linarith
  have h3 : (Nat.log 2 q : ℝ) + 1 ≤ 3 * √(q : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 q)]
  have h4 : (q : ℝ) ≤ q.totient * ((Nat.log 2 q : ℝ) + 1) := by
    exact_mod_cast le_totient_mul q
  have h5 : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq0.le
  have h6 : √(q : ℝ) ≤ 3 * q.totient := by
    have : √(q : ℝ) * √(q : ℝ) ≤ (3 * q.totient) * √(q : ℝ) := by
      rw [h5]
      calc (q : ℝ) ≤ q.totient * ((Nat.log 2 q : ℝ) + 1) := h4
        _ ≤ q.totient * (3 * √(q : ℝ)) := mul_le_mul_of_nonneg_left h3 hφ.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hs0
  rw [inv_eq_one_div, div_le_div_iff₀ hφ hs0]
  linarith
