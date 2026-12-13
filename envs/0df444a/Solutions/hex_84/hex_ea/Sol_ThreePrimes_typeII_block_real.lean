-- Prove2me | solution 1 for ThreePrimes.typeII_block_real
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:20:30.237228+00:00
-- url     : https://prove2.me/submissions/4f64628b-b4c8-4d9c-bdce-b76c5e2115f3

import Mathlib
import Definitions.hex_04.hex_2f.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes
theorem solution {N U V q : ℕ} (hq : 2 ≤ q) (hU : 1 ≤ U) (hV : 1 ≤ V) {M k : ℝ}
    (hM0 : 0 < M) (hk0 : 0 ≤ k) (hMk : M * k ≤ N) (hMU : (U : ℝ) ≤ M) (hMV : M * V ≤ N) :
    M * k * ((4 * k / q + 1) * (2 * M + 4 * q * (1 + Real.log (2 * q)))) ≤ N * WII q N U V := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
  set l := Real.log (2 * q)
  have hl : 0 ≤ l := Real.log_nonneg (by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hMk0 : 0 ≤ M * k := by positivity
  have e1 : M * k * ((4 * k / q + 1) * (2 * M + 4 * q * (1 + l))) =
      8 * (M * k) ^ 2 / q + 16 * ((M * k) * k) * (1 + l) + 2 * M * (M * k) +
        (M * k) * (4 * q * (1 + l)) := by
    field_simp
    ring
  have e2 : (N : ℝ) * WII q N U V = 8 * N ^ 2 / q + 16 * (N ^ 2 / U) * (1 + l) + 2 * N ^ 2 / V +
      N * (4 * q * (1 + l)) := by
    simp only [WII, l]
    field_simp
  rw [e1, e2]
  have i1 : 8 * (M * k) ^ 2 / q ≤ 8 * N ^ 2 / q := by
    gcongr
  have hkU : k ≤ N / U := by
    rw [le_div_iff₀ hU0]
    nlinarith
  have i2 : 16 * ((M * k) * k) * (1 + l) ≤ 16 * (N ^ 2 / U) * (1 + l) := by
    have : (M * k) * k ≤ N * (N / U) := mul_le_mul hMk hkU hk0 hN0
    have h' : (N : ℝ) * (N / U) = N ^ 2 / U := by ring
    rw [h'] at this
    gcongr
  have i3 : 2 * M * (M * k) ≤ 2 * N ^ 2 / V := by
    have hMV' : M ≤ N / V := by rw [le_div_iff₀ hV0]; linarith
    have : M * (M * k) ≤ (N / V) * N := mul_le_mul hMV' hMk hMk0 (by positivity)
    have h' : (N : ℝ) / V * N = N ^ 2 / V := by ring
    rw [h'] at this
    have : 2 * M * (M * k) = 2 * (M * (M * k)) := by ring
    rw [this, mul_div_assoc]
    linarith
  have i4 : (M * k) * (4 * q * (1 + l)) ≤ N * (4 * q * (1 + l)) := by
    gcongr
  linarith
