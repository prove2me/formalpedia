-- Prove2me | solution 1 for AndricaConjecture.andrica_conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-28T13:57:37.040783+00:00
-- url     : https://prove2.me/submissions/b058ff8e-c2cd-4672-a27b-80bd1e218b6d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_0f.hex_eb.Thm_AndricaConjecture_andrica_up_to_maximal_gap_80
import Theorems.hex_ea.hex_1a.Thm_AndricaConjecture_andrica_asymptotic_gap
import Theorems.hex_da.hex_aa.Thm_AndricaConjecture_andrica_iff_gap_form

/-- Andrica's conjecture follows by splitting the primes at the start of the
80th first-occurrence maximal gap. Below that bound the inequality is a known
finite verification; above it, the asymptotic gap form supplies exactly the
inequality that the gap-form equivalence converts into Andrica's inequality. -/
theorem solution (n : Nat) :
    Real.sqrt (Nat.nth Nat.Prime (n + 1) : Real) -
      Real.sqrt (Nat.nth Nat.Prime n : Real) < 1 := by
  by_cases h : Nat.nth Nat.Prime n ≤ 18361375334787046697
  · exact AndricaConjecture.andrica_up_to_maximal_gap_80 n h
  · exact (AndricaConjecture.andrica_iff_gap_form n).mpr
      (AndricaConjecture.andrica_asymptotic_gap n (Nat.lt_of_not_ge h))
