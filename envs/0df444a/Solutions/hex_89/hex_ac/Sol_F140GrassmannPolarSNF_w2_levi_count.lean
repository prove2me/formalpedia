-- Prove2me | solution 1 for F140GrassmannPolarSNF.w2_levi_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:38:11.630461+00:00
-- url     : https://prove2.me/submissions/7b1c46bc-28fd-4863-b5d5-e319d61c44ae

import Mathlib.Tactic

theorem solution : (20 + 1 + 7 + 1 + 1 : Int) = 15 + 15 := by
  norm_num
