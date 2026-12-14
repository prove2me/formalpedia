-- Prove2me | solution 2 for OddPerfectNumber.k_one_q2_five_q3_thirtyone_D15_half_exp3_ge_five_v1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:35.17141+00:00
-- url     : https://prove2.me/submissions/9ed24c98-4f14-4ea0-82de-00999c3f4d06

import Mathlib
theorem solution (a : Nat)
    (ha : 0 < a) (ha1 : a ≠ 1) (ha2 : a ≠ 2) (ha3 : a ≠ 3) (ha4 : a ≠ 4) :
    5 ≤ a := by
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
