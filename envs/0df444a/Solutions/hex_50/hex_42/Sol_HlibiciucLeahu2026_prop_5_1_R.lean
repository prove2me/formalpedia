-- Prove2me | solution 1 for HlibiciucLeahu2026.prop_5_1_R
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T18:10:27.918917+00:00
-- url     : https://prove2.me/submissions/563c7f9b-9a4e-4b4e-b9e0-988a76fa5c5f

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (a b c d h h' ε : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (_hb : b ∈ Set.Icc (0 : ℝ) 1)
    (_hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hac : |a - c| ≤ ε) (hbd : |b - d| ≤ ε) (hh : |h' - h| ≤ ε) :
    |a * b - c * d| ≤ 2 * ε ∧ |(a * b - h') - (c * d - h)| ≤ 3 * ε := by
  have he : a*b-c*d = a*(b-d)+(a-c)*d := by ring
  have hl : |a*b-c*d| ≤ 2*ε := by
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hd.1]
    have h1 : a * |b-d| ≤ ε := (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hbd
    have h2 : |a-c| * d ≤ ε := (mul_le_of_le_one_right (abs_nonneg _) hd.2).trans hac
    linarith only [h1,h2]
  refine ⟨hl, ?_⟩
  rw [show (a*b-h')-(c*d-h) = (a*b-c*d) + -(h'-h) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith only [hl,hh])
