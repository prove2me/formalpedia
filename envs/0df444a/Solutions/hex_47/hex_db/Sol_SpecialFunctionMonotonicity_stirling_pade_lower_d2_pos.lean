-- Prove2me | solution 1 for SpecialFunctionMonotonicity.stirling_pade_lower_d2_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:03:24.65499+00:00
-- url     : https://prove2.me/submissions/9be6c723-a4b6-4934-8000-488c5c33bf1c

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open SpecialFunctionMonotonicity

theorem solution (x : Int) (hx : 0 ≤ x) :
    0 < 214650000 * x ^ 8 + 858600000 * x ^ 7 + 1324998000 * x ^ 6 + 969894000 * x ^ 5
        + 328881600 * x ^ 4 + 42973200 * x ^ 3 + 3110580 * x ^ 2 + 172980 * x + 29791 := by
  positivity
