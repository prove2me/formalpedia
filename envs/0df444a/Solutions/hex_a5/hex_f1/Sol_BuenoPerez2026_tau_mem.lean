-- Prove2me | solution 1 for BuenoPerez2026.tau_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:04:17.672173+00:00
-- url     : https://prove2.me/submissions/1ea84dd6-cde8-4e72-8407-efb68c49ac4b

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution (n : ℕ) (hn : 4 ≤ n) :
    0 < tau n ∧ tau n < 1 ∧ (n : ℝ) - 1 < n - tau n ∧ (n : ℝ) - tau n < n := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ ((n:ℝ)-2)^2+4 by positivity)
  have hs0 := Real.sqrt_nonneg (((n:ℝ)-2)^2+4)
  unfold tau
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith


