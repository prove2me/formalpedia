-- Prove2me | solution 2 for IntervalOrderBalance.gap_inclusion_exclusion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:07.328932+00:00
-- url     : https://prove2.me/submissions/e6e8476b-26fb-475c-9472-2b14fdbb3e49

import Mathlib
import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance
theorem solution (N1 N2 N3 cardA cardB cardU cardI : Nat)
    (hcov : N2 ≤ cardA + cardB)
    (hie : cardA + cardB = cardU + cardI)
    (hU : cardU ≤ N1)
    (hI : cardI ≤ N3) :
    N2 ≤ N1 + N3 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
