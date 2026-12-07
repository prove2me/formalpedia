-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_6_5_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:16:52.643329+00:00
-- url     : https://prove2.me/submissions/3c487d1b-26d5-4ce4-8dd2-e23da13e021c

import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_6_5_b`

Title: Editorial approximation to the second algebraic number.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.5, p. 169, eq. (6.6.12).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution  :
    |(1 / (5 * ((7 / 9 : ℝ) * Real.sqrt 3 - 1)) : ℝ) -
      (5761188 / 10000000 : ℝ)| < (1 / 20000000 : ℝ) := by
  have hs : 0 ≤ Real.sqrt (3 : ℝ) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (3 : ℝ)) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num)
  have hlo : (1732050807568 / 1000000000000 : ℝ) < Real.sqrt 3 := by
    by_contra! h
    have hh := mul_nonneg
      (show 0 ≤ (1732050807568 / 1000000000000 : ℝ) - Real.sqrt 3 by linarith)
      (show 0 ≤ (1732050807568 / 1000000000000 : ℝ) + Real.sqrt 3 by linarith)
    nlinarith only [hh, hsq]
  have hhi : Real.sqrt 3 < (1732050807569 / 1000000000000 : ℝ) := by
    by_contra! h
    have hh := mul_nonneg
      (show 0 ≤ Real.sqrt 3 - (1732050807569 / 1000000000000 : ℝ) by linarith)
      (show 0 ≤ Real.sqrt 3 + (1732050807569 / 1000000000000 : ℝ) by linarith)
    nlinarith only [hh, hsq]
  let d : ℝ := 5 * ((7 / 9 : ℝ) * Real.sqrt 3 - 1)
  have hd : 0 < d := by dsimp [d]; linarith
  change |1 / d - (5761188 / 10000000 : ℝ)| < (1 / 20000000 : ℝ)
  apply abs_lt.mpr
  constructor
  · have h : (5761188 / 10000000 - 1 / 20000000 : ℝ) < 1 / d := by
      apply (lt_div_iff₀ hd).2
      dsimp [d]
      linarith only [hhi]
    linarith
  · have h : 1 / d < (5761188 / 10000000 + 1 / 20000000 : ℝ) := by
      apply (div_lt_iff₀ hd).2
      dsimp [d]
      linarith only [hlo]
    linarith
