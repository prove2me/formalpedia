-- Prove2me | solution 3 for OddPerfectNumber.sigma_five_small_even_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:39.12071+00:00
-- url     : https://prove2.me/submissions/4e66315b-c49c-477d-a21c-219573ac04e9

import Mathlib
theorem solution :
    ((∑ i ∈ Finset.range (2 + 1), 5 ^ i) = 31) ∧
    ((∑ i ∈ Finset.range (4 + 1), 5 ^ i) = 781) ∧
    ((∑ i ∈ Finset.range (6 + 1), 5 ^ i) = 19531) := by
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
