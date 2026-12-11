-- Prove2me | solution 1 for ZetaKernel.height_six_remaining_right_strips
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:47:49.114828+00:00
-- url     : https://prove2.me/submissions/636a763c-d459-41fc-ae32-6726315f0710

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Theorems.hex_d1.hex_d6.Thm_ZetaKernel_rect6_riemannZeta_ne_zero_of_abs_im_le_six

theorem solution (s : ℂ)
    (hhalf : (1 / 2 : ℝ) ≤ s.re) (h1 : s.re < 1)
    (hlo : 2 < |s.im|) (hhi : |s.im| ≤ 6)
    (houtside : s.re < (9 / 16 : ℝ) ∨ (15 / 16 : ℝ) < s.re) :
    riemannZeta s ≠ 0 :=
  ZetaKernel.rect6_riemannZeta_ne_zero_of_abs_im_le_six (by linarith) h1 hhi
