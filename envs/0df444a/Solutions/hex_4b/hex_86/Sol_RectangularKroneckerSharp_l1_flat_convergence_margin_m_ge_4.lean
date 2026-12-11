-- Prove2me | solution 1 for RectangularKroneckerSharp.l1_flat_convergence_margin_m_ge_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:58:58.657382+00:00
-- url     : https://prove2.me/submissions/b1e26a70-6b4d-4068-bb5f-0325503f7df0

import Mathlib.Tactic

theorem solution (m A B C Z0 dpar dW : Int)
    (hm : m ≥ 4) (hdpar : dpar ≥ 1) (hdW : dW ≤ dpar)
    (hZ0 : 3 * Z0 ≤ m * (A + B + C))
    (hpart : 3 * (m * m) - (A + B + C) ≥ m * dpar) :
    3 * ((m * (m * m) - Z0) - (3 * (m * m) - (A + B + C)) - dW) ≥
    (m * m - 3 * m - 3) * dpar ∧ (m * m - 3 * m - 3) * dpar ≥ 1 := by
  have hm0 : (0:Int) ≤ m := by omega
  have hk : m * m - 3 * m - 3 ≥ 1 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hpart hm0, mul_nonneg (by omega : (0:Int) ≤ m - 1) (by linarith : (0:Int) ≤ 3 * (m * m) - (A + B + C) - m * dpar), mul_nonneg (by omega : (0:Int) ≤ m - 1) (by linarith : (0:Int) ≤ dpar - 1), mul_nonneg (by linarith : (0:Int) ≤ m * m - 3 * m - 3) (by linarith : (0:Int) ≤ dpar - 1)]
  · nlinarith
