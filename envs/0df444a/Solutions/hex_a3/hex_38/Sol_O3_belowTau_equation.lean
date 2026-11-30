-- Prove2me | solution 1 for O3.belowTau_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:40.236625+00:00
-- url     : https://prove2.me/submissions/e0241118-e591-4d7a-9c2b-d12cbb2b4ee2

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {M lambda sigma : ℝ}
    (hM : 0 < M) (hlambda : 0 < lambda) (hsigma : 0 < sigma) :
    M * (belowTau M lambda sigma) ^ 2 =
      lambda * sigma * (1 - belowTau M lambda sigma) := by
  have hls : 0 < lambda * sigma := mul_pos hlambda hsigma
  have hfrac : 0 < 4 * M / (lambda * sigma) :=
    div_pos (mul_pos (by norm_num) hM) hls
  have hrad : 0 ≤ 1 + 4 * M / (lambda * sigma) := by linarith
  set s := Real.sqrt (1 + 4 * M / (lambda * sigma)) with hsdef
  have hsqrt : s ^ 2 = 1 + 4 * M / (lambda * sigma) := by
    rw [hsdef]
    exact Real.sq_sqrt hrad
  have hden : 1 + s ≠ 0 := by
    have := Real.sqrt_nonneg (1 + 4 * M / (lambda * sigma))
    rw [← hsdef] at this
    linarith
  have hlsne : lambda * sigma ≠ 0 := ne_of_gt hls
  have hcore :
      4 * M = lambda * sigma * (s ^ 2 - 1) := by
    rw [hsqrt]
    field_simp [hlsne]
    ring
  rw [belowTau, ← hsdef]
  field_simp [hden]
  nlinarith [hcore]
end O3
