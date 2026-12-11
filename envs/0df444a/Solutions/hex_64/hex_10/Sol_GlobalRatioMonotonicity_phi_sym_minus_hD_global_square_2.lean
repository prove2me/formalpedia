-- Prove2me | solution 2 for GlobalRatioMonotonicity.phi_sym_minus_hD_global_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:36:41.223812+00:00
-- url     : https://prove2.me/submissions/be67da5d-ec67-4692-8270-98affb346baf

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM
import Theorems.hex_e9.hex_4b.Thm_GlobalRatioMonotonicity_rat_quad_form_nonneg

open GlobalRatioMonotonicity

theorem solution (x y h : Rat) :
    -(1 + h * h / 3) ≤ x * x + y * y + x * y - 1 - h * (x + y) := by
  have hq : 0 ≤ (x - h / 3) * (x - h / 3) + (y - h / 3) * (y - h / 3) +
      (x - h / 3) * (y - h / 3) :=
    rat_quad_form_nonneg (x - h / 3) (y - h / 3)
  grind
