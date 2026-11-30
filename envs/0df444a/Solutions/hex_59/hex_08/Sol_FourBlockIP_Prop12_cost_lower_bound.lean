-- Prove2me | solution 1 for FourBlockIP.Prop12.cost_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:24:23.828451+00:00
-- url     : https://prove2.me/submissions/1b5c999b-0b56-4f63-a328-f7fe682c70b5

import Mathlib

theorem solution (k w d : ℕ) (hw : w ≤ k) (hd : 1 ≤ d) (t : ℤ) :
    min |(k : ℤ) - t| |t| ≤ (k : ℤ) * d + |(w : ℤ) - t| := by
  have h1 : |(k : ℤ) - t| ≤ |(k : ℤ) - w| + |(w : ℤ) - t| := by
    have := abs_sub_le (k : ℤ) (w : ℤ) t
    linarith
  have h2 : |(k : ℤ) - w| ≤ k := by
    rw [abs_of_nonneg (by omega)]; omega
  have h3 : (k : ℤ) ≤ (k : ℤ) * d := by
    have : (1 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith
  exact le_trans (min_le_left _ _) (by linarith)
