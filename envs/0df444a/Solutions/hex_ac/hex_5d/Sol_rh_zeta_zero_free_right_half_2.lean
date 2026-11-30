-- Prove2me | solution 2 for rh_zeta_zero_free_right_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:33:31.562618+00:00
-- url     : https://prove2.me/submissions/53727fc7-a880-4aae-bc1c-1e3fde4c1e00

import Mathlib
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_7a.hex_32.Thm_riemannHypothesis_iff_zeros_in_strip_on_line



theorem solution (s : ℂ) (h1 : (1 : ℝ) / 2 < s.re) (h2 : s.re < 1) :
    riemannZeta s ≠ 0 :=
  by
  intro hz
  have h := riemannHypothesis_iff_zeros_in_strip_on_line.mp mathlib_riemannHypothesis s hz (by linarith) h2
  linarith
