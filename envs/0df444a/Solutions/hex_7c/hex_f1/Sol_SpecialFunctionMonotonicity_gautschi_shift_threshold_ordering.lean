-- Prove2me | solution 1 for SpecialFunctionMonotonicity.gautschi_shift_threshold_ordering
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:59:53.38996+00:00
-- url     : https://prove2.me/submissions/4236f031-3680-448e-9e8f-214f5c472167

import Mathlib
import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
open SpecialFunctionMonotonicity

theorem solution (p d : Int) (hp : 0 < p) (hpd : p < d) :
    p < 2 * p ∧
    2 * p < d + p ∧
    (p + d) ^ 2 < 4 * p * d + d ^ 2 ∧
    4 * p * d + d ^ 2 < (2 * p + d) ^ 2 := by
  refine ⟨by omega, by omega, ?_, ?_⟩ <;> nlinarith
