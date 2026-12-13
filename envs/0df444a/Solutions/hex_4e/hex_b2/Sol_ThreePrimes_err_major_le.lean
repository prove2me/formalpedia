-- Prove2me | solution 1 for ThreePrimes.err_major_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:22:04.331587+00:00
-- url     : https://prove2.me/submissions/bfbedc50-605b-4f48-bd8e-f464752d1b87

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes
theorem solution {lam ℓ n m P C δ Q2 : ℝ} (hlam1 : 1 ≤ lam) (hlam2ℓ : lam ≤ 2 * ℓ)
    (hP0 : 0 < P) (hPle : P ≤ lam ^ 12) (hC : 0 ≤ C) (hK6 : 24 * 384 * C * 2 ^ 80 ≤ lam ^ 6)
    (hpoly : 1152 * lam ^ 60 ≤ n) (hn : 0 < n) (hm : 0 < m) (hQ2 : Q2 ≤ n * lam ^ 2)
    (hδ0 : 0 ≤ δ) (hδle : δ ≤ 8 * (C * n / ℓ ^ 80) * P ^ 4 + P * lam) :
    P ^ 2 * (3 / 2 * δ * (m * Q2 + m * n)) ≤ m * n ^ 2 / 192 := by
  have hlam0 : 0 < lam := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hQ2n : Q2 + n ≤ 2 * n * lam ^ 2 := by
    have : n ≤ n * lam ^ 2 := le_mul_of_one_le_right hn.le (one_le_pow₀ hlam1)
    linarith
  have hEP : 3 * P ^ 2 * lam ^ 2 * (8 * (C * n / ℓ ^ 80) * P ^ 4) ≤ n / 384 := by
    have hP6 : P ^ 6 ≤ lam ^ 72 := by
      calc P ^ 6 ≤ (lam ^ 12) ^ 6 := pow_le_pow_left₀ hP0.le hPle 6
        _ = lam ^ 72 := by rw [← pow_mul]
    have hℓ80 : lam ^ 80 ≤ 2 ^ 80 * ℓ ^ 80 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hlam0.le hlam2ℓ 80
    have hℓ80' : 0 < ℓ ^ 80 := by positivity
    rw [show 3 * P ^ 2 * lam ^ 2 * (8 * (C * n / ℓ ^ 80) * P ^ 4) =
      24 * C * n * (P ^ 6 * lam ^ 2) / ℓ ^ 80 by ring]
    rw [div_le_div_iff₀ hℓ80' (by norm_num)]
    have h1 : 24 * C * n * (P ^ 6 * lam ^ 2) * 384 ≤ 24 * C * n * lam ^ 74 * 384 := by
      have : P ^ 6 * lam ^ 2 ≤ lam ^ 74 := by
        calc P ^ 6 * lam ^ 2 ≤ lam ^ 72 * lam ^ 2 := by gcongr
          _ = lam ^ 74 := by ring
      gcongr
    have h74 : 0 ≤ n * lam ^ 74 := by positivity
    have h2 : 24 * C * n * lam ^ 74 * 384 * 2 ^ 80 ≤ n * lam ^ 80 := by
      calc 24 * C * n * lam ^ 74 * 384 * 2 ^ 80 = (n * lam ^ 74) * (24 * 384 * C * 2 ^ 80) := by
            ring
        _ ≤ (n * lam ^ 74) * lam ^ 6 := mul_le_mul_of_nonneg_left hK6 h74
        _ = n * lam ^ 80 := by ring
    have h3 : n * lam ^ 80 ≤ n * (2 ^ 80 * ℓ ^ 80) := mul_le_mul_of_nonneg_left hℓ80 hn.le
    have h4 : (2 : ℝ) ^ 80 * (24 * C * n * (P ^ 6 * lam ^ 2) * 384) ≤
        2 ^ 80 * (n * ℓ ^ 80) := by
      calc (2 : ℝ) ^ 80 * (24 * C * n * (P ^ 6 * lam ^ 2) * 384)
          ≤ 2 ^ 80 * (24 * C * n * lam ^ 74 * 384) := by gcongr
        _ = 24 * C * n * lam ^ 74 * 384 * 2 ^ 80 := by ring
        _ ≤ n * (2 ^ 80 * ℓ ^ 80) := h2.trans h3
        _ = 2 ^ 80 * (n * ℓ ^ 80) := by ring
    have := le_of_mul_le_mul_left h4 (by positivity)
    linarith
  have hPl : 3 * P ^ 2 * lam ^ 2 * (P * lam) ≤ n / 384 := by
    have hP3 : P ^ 3 ≤ lam ^ 36 := by
      calc P ^ 3 ≤ (lam ^ 12) ^ 3 := pow_le_pow_left₀ hP0.le hPle 3
        _ = lam ^ 36 := by rw [← pow_mul]
    have h39 : lam ^ 39 ≤ lam ^ 60 := pow_le_pow_right₀ hlam1 (by norm_num)
    calc 3 * P ^ 2 * lam ^ 2 * (P * lam) = 3 * (P ^ 3 * lam ^ 3) := by ring
      _ ≤ 3 * (lam ^ 36 * lam ^ 3) := by gcongr
      _ = 3 * lam ^ 39 := by ring
      _ ≤ n / 384 := by linarith
  have hδ3 : 3 * P ^ 2 * lam ^ 2 * δ ≤ n / 192 := by
    have : 3 * P ^ 2 * lam ^ 2 * δ ≤ 3 * P ^ 2 * lam ^ 2 * (8 * (C * n / ℓ ^ 80) * P ^ 4 + P * lam) :=
      mul_le_mul_of_nonneg_left hδle (by positivity)
    linarith
  calc P ^ 2 * (3 / 2 * δ * (m * Q2 + m * n))
      = 3 / 2 * P ^ 2 * δ * m * (Q2 + n) := by ring
    _ ≤ 3 / 2 * P ^ 2 * δ * m * (2 * n * lam ^ 2) := by gcongr
    _ = m * n * (3 * P ^ 2 * lam ^ 2 * δ) := by ring
    _ ≤ m * n * (n / 192) := by gcongr
    _ = m * n ^ 2 / 192 := by ring
