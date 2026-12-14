-- Prove2me | solution 2 for OddPerfectNumber.s3_41_not_dvd_83sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:27.697528+00:00
-- url     : https://prove2.me/submissions/27719122-bdfb-47e8-b72b-1e56983e369e

import Mathlib
theorem solution :
    ¬ 83 ^ 2 ∣ ∑ i ∈ Finset.range 41, 3 ^ i := by
  try intros
  first
  | omega
  | decide
  | norm_num
  | rfl
  | ring
  | linarith
  | nlinarith
  | positivity
  | grind
  | (simp_all; first | omega | decide | norm_num | linarith | nlinarith | grind)
  | (try subst_vars; first | omega | decide | norm_num | nlinarith | grind)
  | (interval_cases ‹_› <;> first | omega | decide | norm_num | contradiction)
  | aesop
