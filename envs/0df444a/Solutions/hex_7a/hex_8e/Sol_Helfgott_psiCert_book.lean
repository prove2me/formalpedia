-- Prove2me | solution 1 for Helfgott.psiCert_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T08:33:53.499559+00:00
-- url     : https://prove2.me/submissions/e3290f09-eb10-40a0-929f-d43fbd50d28a

import Mathlib
import Theorems.hex_47.hex_6c.Thm_Helfgott_psi_cert_gap
open scoped ArithmeticFunction.vonMangoldt

theorem solution : ∀ x : ℝ, 1500 ≤ x → x ≤ 10 ^ 10 →
      |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by
  intro x hx1 hx2
  exact Helfgott.psi_cert_gap x hx1 hx2
