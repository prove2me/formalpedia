-- Prove2me | solution 2 for LongGapsBetweenPrimes.gapScale_eq_coverScale_log
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:03.754481+00:00
-- url     : https://prove2.me/submissions/ca48ee16-8425-4184-af57-b34a05a5fa83

import Mathlib
import Definitions.hex_eb.hex_5d.Def_LongGapsBetweenPrimes
set_option autoImplicit true
open LongGapsBetweenPrimes
noncomputable section
theorem solution (X : ℝ) : gapScale X = coverScale (Real.log X) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
