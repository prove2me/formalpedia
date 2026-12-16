-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a286430
-- status  : ACCEPTED   (disprove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:10.357486+00:00
-- url     : https://prove2.me/submissions/96a687cd-4034-4067-87c2-ab8c94be7d88

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_bd.hex_d8.Def_Sublemma_Defs_oeis_a286430

set_option autoImplicit false

open Sublemma.Defs.oeis_a286430
open Finset
open scoped Pointwise
open PowerSeries
open Problem

theorem solution : ¬ ((∀ (n : ℕ) (hn : 4 ≤ n), (leastWater n : ℤ) = 8*(n:ℤ)^2-30*n+28) ∧
    (∀ (n : ℕ) (hn : 2 < n), (leastWater n:ℤ) = 3*(leastWater (n-1):ℤ)-3*(leastWater (n-2):ℤ)+leastWater (n-3)) ∧
    (series leastWater*(1-X)^3 = 2*X^4*(18-15*X+5*X^2))) := by
  rintro ⟨h1, h2, h3⟩
  have e4 := h1 4 (by norm_num)
  have e5 := h1 5 (by norm_num)
  have e6 := h1 6 (by norm_num)
  have r6 := h2 6 (by norm_num)
  have r5 := h2 5 (by norm_num)
  have r4 := h2 4 (by norm_num)
  have r3 := h2 3 (by norm_num)
  norm_num at e4 e5 e6 r6 r5 r4 r3
  have c := congrArg (PowerSeries.constantCoeff (R := ℤ)) h3
  simp [Problem.series] at c
  omega
