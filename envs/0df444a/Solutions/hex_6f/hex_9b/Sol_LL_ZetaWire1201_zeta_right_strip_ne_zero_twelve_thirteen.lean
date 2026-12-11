-- Prove2me | solution 1 for LL_ZetaWire1201.zeta_right_strip_ne_zero_twelve_thirteen
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:40:23.165325+00:00
-- url     : https://prove2.me/submissions/1aa9dc8f-5aaa-46f3-bf19-029852f8fa86

import Mathlib
import Theorems.hex_bd.hex_06.Thm_RHHeight1000_verified_height_bulk

open Complex
open scoped ComplexConjugate

theorem solution {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 12 < ρ.im) (ht : ρ.im ≤ 13) : riemannZeta ρ ≠ 0 := by
  intro hz
  have hi : |ρ.im| ≤ 1000 := by
    rw [abs_of_pos (by linarith : 0 < ρ.im)]
    linarith
  have hline := RHHeight1000.verified_height_bulk ρ hz (by linarith) h1 hi
  linarith
