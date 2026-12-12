-- Prove2me | solution 1 for YM247.d4_unit_cube_unique_omitted_vertex
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:21:41.051133+00:00
-- url     : https://prove2.me/submissions/f2a9dcb8-25cf-4baa-95ba-6f527416f629

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution : checkAllD4CubeCorners = true := by
  decide +kernel
