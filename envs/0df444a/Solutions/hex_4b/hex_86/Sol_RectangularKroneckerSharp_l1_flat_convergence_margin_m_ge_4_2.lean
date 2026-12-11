-- Prove2me | solution 2 for RectangularKroneckerSharp.l1_flat_convergence_margin_m_ge_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:00:32.988614+00:00
-- url     : https://prove2.me/submissions/c51e0479-58cb-428f-b33a-a9dd5edf2ba4

import Theorems.hex_69.hex_fd.Thm_RectangularKroneckerSharp_universal_pole_gap_cleared

open RectangularKroneckerSharp

theorem solution (m A B C Z0 dpar dW : Int)
    (hm : m ≥ 4) (hdpar : dpar ≥ 1) (hdW : dW ≤ dpar)
    (hZ0 : 3 * Z0 ≤ m * (A + B + C))
    (hpart : 3 * (m * m) - (A + B + C) ≥ m * dpar) :
    3 * ((m * (m * m) - Z0) - (3 * (m * m) - (A + B + C)) - dW) ≥
    (m * m - 3 * m - 3) * dpar ∧ (m * m - 3 * m - 3) * dpar ≥ 1 := by
  have hgap := universal_pole_gap_cleared m A B C Z0 hZ0
  have hmul : (m - 3) * (3 * (m * m) - (A + B + C)) ≥ (m - 3) * (m * dpar) :=
    Int.mul_le_mul_of_nonneg_left hpart (by omega)
  have hexp : (m - 3) * (m * dpar) - 3 * dpar = (m * m - 3 * m - 3) * dpar := by
    rw [← Int.mul_assoc (m - 3) m dpar, ← Int.sub_mul]
    have e : (m - 3) * m = m * m - 3 * m := Int.sub_mul m 3 m
    rw [e]
  have hquad : m * m - 3 * m - 3 ≥ 1 := by
    have h4 : m * m ≥ 4 * m := Int.mul_le_mul_of_nonneg_right hm (by omega)
    omega
  have hpos : (m * m - 3 * m - 3) * dpar ≥ 1 * 1 :=
    Int.mul_le_mul hquad hdpar (by omega) (by omega)
  exact ⟨by omega, by omega⟩
