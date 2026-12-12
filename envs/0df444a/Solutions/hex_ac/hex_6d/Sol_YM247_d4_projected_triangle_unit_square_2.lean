-- Prove2me | solution 2 for YM247.d4_projected_triangle_unit_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:23:53.43096+00:00
-- url     : https://prove2.me/submissions/77f77d29-f11c-4b47-b20f-5b701b3bfd8e

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution :
    myAll (fun p =>
      let min0 := intMin 0 (intMin p.1.1 p.2.1)
      let max0 := intMax 0 (intMax p.1.1 p.2.1)
      let min1 := intMin 0 (intMin p.1.2.1 p.2.2.1)
      let max1 := intMax 0 (intMax p.1.2.1 p.2.2.1)
      intLe (max0 - min0) 1 && intLe (max1 - min1) 1) d4OriginTriangles = true :=
  rfl
