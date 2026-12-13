-- Prove2me | solution 1 for ThreePrimes.err_minor_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:22:04.146921+00:00
-- url     : https://prove2.me/submissions/fec0ec70-6ea7-4156-b543-ae13acc2cc03

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes
theorem solution {lam n m P Q2 : ℝ} (hlam : 100000 ≤ lam) (hP : lam ^ 12 / 2 ≤ P)
    (hn : 0 < n) (hm : 0 < m) (hQ2 : Q2 ≤ n * lam ^ 2) :
    173 * lam ^ 3 * n / Real.sqrt P * (m * Q2) ≤ m * n ^ 2 / 192 := by
  have hlam0 : 0 < lam := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hsqrtP : 0 < Real.sqrt P := Real.sqrt_pos.2 hP0
  have hsq : lam ^ 6 / 2 ≤ Real.sqrt P := by
    rw [Real.le_sqrt (by positivity) hP0.le]
    have : (lam ^ 6 / 2) ^ 2 = lam ^ 12 / 4 := by ring
    have : 0 ≤ lam ^ 12 := by positivity
    linarith
  have hS0 : 0 ≤ 173 * lam ^ 3 * n / Real.sqrt P := by positivity
  have h1 : 173 * lam ^ 3 * n / Real.sqrt P * Q2 ≤ 173 * lam ^ 5 * n ^ 2 / Real.sqrt P := by
    calc 173 * lam ^ 3 * n / Real.sqrt P * Q2 ≤ 173 * lam ^ 3 * n / Real.sqrt P * (n * lam ^ 2) :=
          mul_le_mul_of_nonneg_left hQ2 hS0
      _ = 173 * lam ^ 5 * n ^ 2 / Real.sqrt P := by ring
  have h2 : 173 * lam ^ 5 * n ^ 2 / Real.sqrt P ≤ n ^ 2 / 192 := by
    rw [div_le_div_iff₀ hsqrtP (by norm_num)]
    have h5 : 0 < lam ^ 5 := by positivity
    have h6 : 173 * 192 * 2 * lam ^ 5 ≤ lam ^ 6 := by
      rw [pow_succ]
      have : (173 * 192 * 2 : ℝ) ≤ lam := by linarith
      exact mul_le_mul_of_nonneg_right this h5.le |>.trans_eq (by ring)
    have hn2 : 0 ≤ n ^ 2 := sq_nonneg n
    calc 173 * lam ^ 5 * n ^ 2 * 192 = (173 * 192 * 2 * lam ^ 5) * (n ^ 2 / 2) := by ring
      _ ≤ lam ^ 6 * (n ^ 2 / 2) := by gcongr
      _ = n ^ 2 * (lam ^ 6 / 2) := by ring
      _ ≤ n ^ 2 * Real.sqrt P := by gcongr
  calc 173 * lam ^ 3 * n / Real.sqrt P * (m * Q2) =
        m * (173 * lam ^ 3 * n / Real.sqrt P * Q2) := by ring
    _ ≤ m * (n ^ 2 / 192) := mul_le_mul_of_nonneg_left (h1.trans h2) hm.le
    _ = m * n ^ 2 / 192 := by ring
