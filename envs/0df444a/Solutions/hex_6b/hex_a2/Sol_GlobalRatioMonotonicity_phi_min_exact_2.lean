-- Prove2me | solution 2 for GlobalRatioMonotonicity.phi_min_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:35:28.082931+00:00
-- url     : https://prove2.me/submissions/12b1bf4a-88ec-4009-9337-b64815207d7d

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM
import Theorems.hex_6c.hex_25.Thm_GlobalRatioMonotonicity_rat_sq_nonneg

open GlobalRatioMonotonicity

theorem solution (u : Rat) : -9 / 8 ≤ 2 * u * u - u - 1 := by
  have hsq : 0 ≤ (4 * u - 1) * (4 * u - 1) := rat_sq_nonneg (4 * u - 1)
  grind
