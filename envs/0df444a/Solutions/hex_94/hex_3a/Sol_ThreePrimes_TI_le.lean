-- Prove2me | solution 1 for ThreePrimes.TI_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:21:32.765001+00:00
-- url     : https://prove2.me/submissions/65e03526-2962-4d9b-86e3-e2499949d970

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes
theorem solution {q N U : ℕ} {p : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : 1 ≤ q) (hqN : q ≤ N)
    (hU : 1 ≤ U) (hUN : U ≤ N) :
    TI q N U ≤ (1 + Real.log (2 * N)) * (16 * U + 8 * q + 8 * N / p) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlq : Real.log (2 * q) ≤ Real.log (2 * N) :=
    Real.log_le_log (by positivity) (by have : (q : ℝ) ≤ N := by exact_mod_cast hqN
                                        linarith)
  have hlq0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  have hlU : Real.log U ≤ Real.log (2 * N) := Real.log_le_log (by exact_mod_cast hU) (by
    have : (U : ℝ) ≤ N := by exact_mod_cast hUN
    have : (0 : ℝ) ≤ N := by positivity
    linarith)
  have hlU0 : 0 ≤ Real.log U := Real.log_natCast_nonneg U
  have hNq : (N : ℝ) / q ≤ N / p := div_le_div_of_nonneg_left (by positivity) hp hpq
  unfold TI
  have e1 : (4 * (U : ℝ) / q + 1) * (4 * q * (1 + Real.log (2 * q))) =
      (16 * U + 4 * q) * (1 + Real.log (2 * q)) := by field_simp; ring
  rw [e1]
  have h1 : (16 * (U : ℝ) + 4 * q) * (1 + Real.log (2 * q)) ≤
      (16 * U + 4 * q) * (1 + Real.log (2 * N)) := by gcongr
  have h2 : 8 * (N : ℝ) / q * (1 + Real.log U) ≤ 8 * (N / p) * (1 + Real.log (2 * N)) := by
    rw [mul_div_assoc]; gcongr
  have h3 : (4 : ℝ) * q ≤ 4 * q * (1 + Real.log (2 * N)) := by
    have : 0 ≤ Real.log (2 * N) := hlq0.trans hlq
    nlinarith
  rw [show (8 : ℝ) * N / p = 8 * (N / p) by ring]
  linarith
