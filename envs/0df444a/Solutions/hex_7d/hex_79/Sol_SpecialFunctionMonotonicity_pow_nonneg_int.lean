-- Prove2me | solution 1 for SpecialFunctionMonotonicity.pow_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:59:25.781469+00:00
-- url     : https://prove2.me/submissions/0fbd3a7d-2031-4611-be37-ffb548dd7931

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (x : Int) (hx : 0 ≤ x) : ∀ k : Nat, 0 ≤ x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := solution x hx k
    have h : x ^ (k + 1) = x ^ k * x := by grind
    rw [h]
    exact Int.mul_nonneg ih hx
