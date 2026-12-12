-- Prove2me | solution 2 for SpecialFunctionMonotonicity.stirling_pade_bounds_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:50:33.726378+00:00
-- url     : https://prove2.me/submissions/3aa61e43-b87e-40fa-974f-b69f8fd23524

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (x : Int) (hx : 1 ≤ x) :
    (60 * x ^ 2 + 2) < 5 * x * (12 * x + 1) ∧
    5 * x * (360 * x * (7 * x ^ 2 + 2)) < (210 * x ^ 2 + 53) * (60 * x ^ 2 + 2) ∧
    (210 * x ^ 2 + 53) * (12 * x) < 360 * x * (7 * x ^ 2 + 2) := by
  have h1 : 5 * x * (12 * x + 1) - (60 * x ^ 2 + 2) = 5 * x - 2 := by grind
  have h2 : (210 * x ^ 2 + 53) * (60 * x ^ 2 + 2) - 5 * x * (360 * x * (7 * x ^ 2 + 2)) = 106 := by
    grind
  have h3 : 360 * x * (7 * x ^ 2 + 2) - (210 * x ^ 2 + 53) * (12 * x) = 84 * x := by grind
  omega
