-- Prove2me | solution 1 for LefebvreVariations.xi_zeros_real_re_le_hundred
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:40:33.591314+00:00
-- url     : https://prove2.me/submissions/6bc565f1-a7cd-4e9c-b594-1e50fb94f41b

import Mathlib
import Theorems.hex_d9.hex_78.Thm_BroughanRH_xiZerosReal

set_option autoImplicit false

theorem solution :
    let xi (s : ℂ) : ℂ := (1 + s * (s-1) * completedRiemannZeta₀ s) / 2
    ∀ z : ℂ, xi (1/2 + Complex.I * z) = 0 → |z.re| ≤ 100 → z.im = 0 := by
  intro xi z hz _
  exact BroughanRH.xiZerosReal z hz
