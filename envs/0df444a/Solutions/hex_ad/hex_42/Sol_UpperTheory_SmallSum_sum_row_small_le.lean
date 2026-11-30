-- Prove2me | solution 1 for UpperTheory.SmallSum.sum_row_small_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:26:28.523603+00:00
-- url     : https://prove2.me/submissions/7122a632-e0e1-4c89-a0ee-32786bc10796

import Mathlib
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Theorems.hex_fa.hex_bc.Thm_UpperTheory_SmallSum_sum_log_small_le_log

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.SmallSum
open Finset
namespace UpperTheory.SmallSum
theorem _root_.solution {Q n : ℕ} {x C L fm b : ℝ} (hQ : Q ≠ 0) (hQn : Q ≤ n ^ 2) (hx : 1 ≤ x) (hC : 0 < C)
    (hn : (n : ℝ) ≤ x ^ C) (hL : (C + 3) ^ 2 * (1 + Real.log x) ^ 2 ≤ L) (hb : x ^ C * L ≤ b) (hfm : 1 ≤ fm)
    (T : Finset ℕ) (hT : ∀ l ∈ T, l ∈ Q.primeFactors ∨ l = 3) :
    ∑ l ∈ T, Real.log l * (C * fm * b * Real.log x + C * x ^ C * L ^ 2) ≤ 8 * C * fm * b * L ^ 2 := by
  have hy : 0 ≤ Real.log x := Real.log_nonneg hx
  have hP : 0 ≤ x ^ C := Real.rpow_nonneg (by linarith) C
  have hsum := sum_log_small_le_log hQ hQn (by linarith : (0 : ℝ) < x) hn T hT
  have hL1 : 1 ≤ L := by
    have a1 : 1 ≤ (C + 3) ^ 2 := by nlinarith
    have a2 : 1 ≤ (1 + Real.log x) ^ 2 := by nlinarith
    exact le_trans (one_le_mul_of_one_le_of_one_le a1 a2) hL
  have hL0 : 0 ≤ L := by linarith
  have hb0 : 0 ≤ b := le_trans (mul_nonneg hP hL0) hb
  have hw0 : 0 ≤ 2 * C * Real.log x + 2 := by nlinarith
  have e1 : 2 * C * Real.log x + 2 ≤ (2 * C + 2) * (1 + Real.log x) := by nlinarith
  have e2 : 2 * C + 2 ≤ (C + 3) ^ 2 := by nlinarith
  have e3 : (2 * C * Real.log x + 2) * (1 + Real.log x) ≤ L := by
    calc (2 * C * Real.log x + 2) * (1 + Real.log x)
        ≤ (2 * C + 2) * (1 + Real.log x) * (1 + Real.log x) :=
          mul_le_mul_of_nonneg_right e1 (by linarith)
      _ = (2 * C + 2) * (1 + Real.log x) ^ 2 := by ring
      _ ≤ (C + 3) ^ 2 * (1 + Real.log x) ^ 2 := mul_le_mul_of_nonneg_right e2 (sq_nonneg _)
      _ ≤ L := hL
  have hw2 : 2 * C * Real.log x + 2 ≤ L :=
    le_trans (le_mul_of_one_le_right hw0 (by linarith)) e3
  have hw1 : (2 * C * Real.log x + 2) * Real.log x ≤ L ^ 2 := by
    have : (2 * C * Real.log x + 2) * Real.log x ≤ (2 * C * Real.log x + 2) * (1 + Real.log x) :=
      mul_le_mul_of_nonneg_left (by linarith) hw0
    nlinarith
  have hCfb : 0 ≤ C * fm * b := mul_nonneg (mul_nonneg hC.le (by linarith)) hb0
  have hS : 0 ≤ C * fm * b * Real.log x + C * x ^ C * L ^ 2 :=
    add_nonneg (mul_nonneg hCfb hy) (mul_nonneg (mul_nonneg hC.le hP) (sq_nonneg _))
  have t1 : (2 * C * Real.log x + 2) * (C * fm * b * Real.log x) ≤ C * fm * b * L ^ 2 := by
    calc (2 * C * Real.log x + 2) * (C * fm * b * Real.log x)
        = (C * fm * b) * ((2 * C * Real.log x + 2) * Real.log x) := by ring
      _ ≤ (C * fm * b) * L ^ 2 := mul_le_mul_of_nonneg_left hw1 hCfb
  have t2 : (2 * C * Real.log x + 2) * (C * x ^ C * L ^ 2) ≤ C * fm * b * L ^ 2 := by
    calc (2 * C * Real.log x + 2) * (C * x ^ C * L ^ 2)
        ≤ L * (C * x ^ C * L ^ 2) :=
          mul_le_mul_of_nonneg_right hw2 (mul_nonneg (mul_nonneg hC.le hP) (sq_nonneg _))
      _ = C * L ^ 2 * (x ^ C * L) := by ring
      _ ≤ C * L ^ 2 * b := mul_le_mul_of_nonneg_left hb (mul_nonneg hC.le (sq_nonneg _))
      _ ≤ C * L ^ 2 * (b * fm) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hb0 hfm) (mul_nonneg hC.le (sq_nonneg _))
      _ = C * fm * b * L ^ 2 := by ring
  have hpos : 0 ≤ C * fm * b * L ^ 2 := mul_nonneg hCfb (sq_nonneg _)
  rw [← Finset.sum_mul]
  calc (∑ l ∈ T, Real.log l) * (C * fm * b * Real.log x + C * x ^ C * L ^ 2)
      ≤ (2 * C * Real.log x + 2) * (C * fm * b * Real.log x + C * x ^ C * L ^ 2) :=
        mul_le_mul_of_nonneg_right hsum hS
    _ = (2 * C * Real.log x + 2) * (C * fm * b * Real.log x)
        + (2 * C * Real.log x + 2) * (C * x ^ C * L ^ 2) := by ring
    _ ≤ 8 * C * fm * b * L ^ 2 := by linarith
end UpperTheory.SmallSum
