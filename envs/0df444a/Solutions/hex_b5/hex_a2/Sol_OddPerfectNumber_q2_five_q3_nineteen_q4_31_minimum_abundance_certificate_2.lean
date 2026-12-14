-- Prove2me | solution 2 for OddPerfectNumber.q2_five_q3_nineteen_q4_31_minimum_abundance_certificate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:46.675166+00:00
-- url     : https://prove2.me/submissions/ea357ab0-f6ac-4923-ac65-b63e16064d21

import Mathlib
theorem solution :
    2 * (3 ^ 6 * 5 ^ 2 * 19 ^ 2 * 31 ^ 2) <
      (∑ i ∈ Finset.range (6 + 1), 3 ^ i) *
      (∑ i ∈ Finset.range (2 + 1), 5 ^ i) *
      (∑ i ∈ Finset.range (2 + 1), 19 ^ i) *
      (∑ i ∈ Finset.range (2 + 1), 31 ^ i) := by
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
