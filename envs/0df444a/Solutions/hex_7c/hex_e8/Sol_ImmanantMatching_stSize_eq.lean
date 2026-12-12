-- Prove2me | solution 1 for ImmanantMatching.stSize_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:53:39.484327+00:00
-- url     : https://prove2.me/submissions/b49ccbac-c448-477a-9774-01a798e8ba01

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Theorems.hex_61.hex_ef.Thm_ImmanantMatching_coreSize_double

open ImmanantMatching

theorem solution (s w : Nat) : 2 * stSize s w = s * (s + 1) + 4 * w := by
  unfold stSize
  have hc := coreSize_double s
  omega
