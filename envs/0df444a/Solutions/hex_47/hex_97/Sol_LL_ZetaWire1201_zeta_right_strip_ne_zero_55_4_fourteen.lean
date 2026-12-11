-- Prove2me | solution 1 for LL_ZetaWire1201.zeta_right_strip_ne_zero_55_4_fourteen
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:40:13.714299+00:00
-- url     : https://prove2.me/submissions/56ccd854-c2d1-43b0-9f7c-bf84fef019d5

import Mathlib
import Theorems.hex_bd.hex_06.Thm_RHHeight1000_verified_height_bulk

open Complex
open scoped ComplexConjugate

theorem solution {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 55 / 4 < ρ.im) (ht : ρ.im ≤ 14) : riemannZeta ρ ≠ 0 := by
  intro hz
  have hi : |ρ.im| ≤ 1000 := by
    rw [abs_of_pos (by linarith : 0 < ρ.im)]
    linarith
  have hline := RHHeight1000.verified_height_bulk ρ hz (by linarith) h1 hi
  linarith
