-- Prove2me | solution 8 for Riemann_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:33:27.09982+00:00
-- url     : https://prove2.me/submissions/129cc40e-a943-48f3-87e0-f2ba2da5ec21

import Mathlib
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_7a.hex_32.Thm_riemannHypothesis_iff_zeros_in_strip_on_line



theorem solution :
    ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 :=
  fun s h0 h1 hz => riemannHypothesis_iff_zeros_in_strip_on_line.mp mathlib_riemannHypothesis s hz h0 h1
