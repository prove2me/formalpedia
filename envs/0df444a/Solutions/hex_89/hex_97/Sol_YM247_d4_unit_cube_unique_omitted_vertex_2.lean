-- Prove2me | solution 2 for YM247.d4_unit_cube_unique_omitted_vertex
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:25:06.831368+00:00
-- url     : https://prove2.me/submissions/af2edce3-c2b0-4c96-834e-fc0562153bf2

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution : checkAllD4CubeCorners = true :=
  rfl
