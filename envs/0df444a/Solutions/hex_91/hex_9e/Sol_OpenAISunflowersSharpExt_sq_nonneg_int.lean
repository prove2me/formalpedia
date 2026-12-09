-- Prove2me | solution 1 for OpenAISunflowersSharpExt.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:00:56.872935+00:00
-- url     : https://prove2.me/submissions/c241423f-be75-4b80-bd10-6aaba9e3aa72

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      change (-(Int.ofNat (n + 1))) * (-(Int.ofNat (n + 1))) = _
      rw [Int.neg_mul_neg]; rfl
    rw [h]; exact Int.natCast_nonneg _
