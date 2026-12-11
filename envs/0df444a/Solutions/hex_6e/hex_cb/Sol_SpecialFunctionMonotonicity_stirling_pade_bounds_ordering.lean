-- Prove2me | solution 1 for SpecialFunctionMonotonicity.stirling_pade_bounds_ordering
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:59:51.346158+00:00
-- url     : https://prove2.me/submissions/d986ea87-c401-4139-8baa-56e14068b84b

import Mathlib
import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
open SpecialFunctionMonotonicity

theorem solution (x : Int) (hx : 1 ≤ x) :
    (60 * x ^ 2 + 2) < 5 * x * (12 * x + 1) ∧
    5 * x * (360 * x * (7 * x ^ 2 + 2)) < (210 * x ^ 2 + 53) * (60 * x ^ 2 + 2) ∧
    (210 * x ^ 2 + 53) * (12 * x) < 360 * x * (7 * x ^ 2 + 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x-1), mul_pos (by omega : (0:Int) < x) (by omega : (0:Int) < x), pow_pos (by omega : (0:Int) < x) 3, pow_pos (by omega : (0:Int) < x) 4]
