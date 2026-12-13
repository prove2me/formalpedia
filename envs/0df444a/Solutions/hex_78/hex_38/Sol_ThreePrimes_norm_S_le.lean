-- Prove2me | solution 1 for ThreePrimes.norm_S_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:32:59.897013+00:00
-- url     : https://prove2.me/submissions/f650cc14-991b-4ee1-8732-6a85b5301277

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov
import Theorems.hex_cc.hex_b7.Thm_ThreePrimes_S_vaughan
import Theorems.hex_d1.hex_69.Thm_ThreePrimes_norm_sum_low_le
import Theorems.hex_8d.hex_f0.Thm_ThreePrimes_norm_sum_typeI_log_le
import Theorems.hex_eb.hex_59.Thm_ThreePrimes_norm_sum_typeI_conv_le
import Theorems.hex_0e.hex_36.Thm_ThreePrimes_norm_sum_typeII_le

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes
theorem solution {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {N U V : ℕ} (hN : 1 ≤ N) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUV : U * V ≤ N) :
    ‖S N α‖ ≤ V * Real.log N + 4 * Real.log (N + 1) * TI q N U +
      Real.log (N + 1) * TI q N (U * V) +
      (Nat.log 2 N + 1) * (Real.log N * √(N * WII q N U V)) := by
  have hUN : U ≤ N := le_trans (Nat.le_mul_of_pos_right U (by omega)) hUV
  rw [S_vaughan N U V α]
  have h0 := norm_sum_low_le N V α
  have h1 := norm_sum_typeI_log_le hq hcop hα hN hUN
  have h2 := norm_sum_typeI_conv_le hq hcop hα (V := V) hN hUV
  have h3 := norm_sum_typeII_le hq hcop hα (N := N) hU hV
  set A0 := ∑ n ∈ Ioc 0 N, (low Λ V n : ℂ) * e (n * α)
  set A1 := ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * ArithmeticFunction.log) n : ℂ) *
    e (n * α)
  set A2 := ∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
    (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)
  set A3 := ∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
    (ζ : ArithmeticFunction ℝ)) n : ℂ) * e (n * α)
  have : ‖A0 + A1 - A2 + A3‖ ≤ ‖A0‖ + ‖A1‖ + ‖A2‖ + ‖A3‖ := by
    calc ‖A0 + A1 - A2 + A3‖ ≤ ‖A0 + A1 - A2‖ + ‖A3‖ := norm_add_le _ _
      _ ≤ ‖A0 + A1‖ + ‖A2‖ + ‖A3‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖A0‖ + ‖A1‖ + ‖A2‖ + ‖A3‖ := by gcongr; exact norm_add_le _ _
  linarith
