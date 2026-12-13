-- Prove2me | solution 1 for ThreePrimes.WII_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:21:33.182637+00:00
-- url     : https://prove2.me/submissions/8ad67d4c-7fa4-4ddc-b70e-b92c4590c2a9

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes
theorem solution {q N U V : ℕ} {p : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : 1 ≤ q) (hqN : q ≤ N)
    (hU : 1 ≤ U) (hV : 1 ≤ V) :
    WII q N U V ≤ (1 + Real.log (2 * N)) * (8 * N / p + 16 * N / U + 2 * N / V + 4 * q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
  have hlq : Real.log (2 * q) ≤ Real.log (2 * N) :=
    Real.log_le_log (by positivity) (by have : (q : ℝ) ≤ N := by exact_mod_cast hqN
                                        linarith)
  have hlq0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  have hl0 : 0 ≤ Real.log (2 * N) := hlq0.trans hlq
  have hNq : (N : ℝ) / q ≤ N / p := div_le_div_of_nonneg_left (by positivity) hp hpq
  unfold WII
  have h1 : 8 * (N : ℝ) / q ≤ (1 + Real.log (2 * N)) * (8 * N / p) := by
    rw [mul_div_assoc, mul_div_assoc]
    nlinarith [div_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hp.le]
  have h2 : 16 * (N : ℝ) * (1 + Real.log (2 * q)) / U ≤ (1 + Real.log (2 * N)) * (16 * N / U) := by
    rw [mul_div_assoc', mul_comm]
    gcongr
  have h3 : 2 * (N : ℝ) / V ≤ (1 + Real.log (2 * N)) * (2 * N / V) := by
    have : 0 ≤ 2 * (N : ℝ) / V := by positivity
    nlinarith
  have h4 : 4 * (q : ℝ) * (1 + Real.log (2 * q)) ≤ (1 + Real.log (2 * N)) * (4 * q) := by
    rw [mul_comm]; gcongr
  nlinarith
