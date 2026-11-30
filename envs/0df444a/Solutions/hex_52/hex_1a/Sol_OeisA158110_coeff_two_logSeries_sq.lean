-- Prove2me | solution 1 for OeisA158110.coeff_two_logSeries_sq
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-27T07:00:28.304584+00:00
-- url     : https://prove2.me/submissions/cc362056-a7af-4bff-be22-676c109189d2

import Mathlib
import Definitions.hex_00.hex_37.Def_OeisA158110_Series
set_option autoImplicit false
open PowerSeries
open Finset
open OeisA158110 (logSeries)

/-!
Degree-2 coefficient of $L^2$: with $[x^0]L=0$, the antidiagonal sum collapses to
$([x^1]L)^2$.
-/

private lemma const_logSeries : (constantCoeff (logSeries 2 3) : ℚ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [logSeries, coeff_mk]

theorem solution :
    coeff 2 ((logSeries 2 3) ^ 2) = (coeff 1 (logSeries 2 3)) ^ 2 := by
  set L := logSeries 2 3
  rw [pow_two, coeff_mul]
  have had :
      (HasAntidiagonal.antidiagonal (2 : ℕ) : Finset (ℕ × ℕ)) =
        {(0, 2), (1, 1), (2, 0)} := by
    decide
  rw [had, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have h0 : coeff 0 L = 0 := by
    simpa [coeff_zero_eq_constantCoeff_apply] using const_logSeries
  simp [h0]
  ring
