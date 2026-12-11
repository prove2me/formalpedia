-- Prove2me | solution 1 for LefebvreVariations.kaneko_le_100000
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:40:36.132752+00:00
-- url     : https://prove2.me/submissions/f8135f22-add6-456b-8a69-bcaf3e70d20b

import Mathlib
import Theorems.hex_9a.hex_a8.Thm_BroughanRH_kaneko

set_option autoImplicit false

theorem solution :
    ∀ n : ℕ, 60 < n → n ≤ 100000 →
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) ≤
        Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ) := by
  intro n hn _
  exact BroughanRH.kaneko n hn
