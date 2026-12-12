-- Prove2me | solution 1 for YM247.d4_symplectic_flux_unit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:20:25.191526+00:00
-- url     : https://prove2.me/submissions/71d919e5-99dd-4ae9-b464-4d7e68528f1a

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution :
    myAll (fun p =>
      let f := sympB p.1 p.2
      intEq (f * f) 1) d4OriginTriangles = true :=
  rfl
