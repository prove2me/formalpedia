-- Prove2me | solution 1 for Width3Beyond3Tenths.thm38_s5_exact_area_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:30:35.575829+00:00
-- url     : https://prove2.me/submissions/c9a8bd55-e593-40c9-8618-112176119f5f

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution : sumArea64 (qtreeLeaves s5Tree) = 4096 := by
  decide +kernel
