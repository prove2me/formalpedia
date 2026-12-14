-- Prove2me | solution 2 for OddPerfectNumber.s3_113_not_dvd_227sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:27.786041+00:00
-- url     : https://prove2.me/submissions/d4127b31-3b3a-4897-acb6-dd014a1c81ae

import Mathlib
theorem solution :
    ¬ 227 ^ 2 ∣ ∑ i ∈ Finset.range 113, 3 ^ i := by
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
