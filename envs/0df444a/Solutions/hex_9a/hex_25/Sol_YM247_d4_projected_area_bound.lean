-- Prove2me | solution 1 for YM247.d4_projected_area_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:21:26.285071+00:00
-- url     : https://prove2.me/submissions/34c389f8-2416-4c6b-825f-7a79559189ab

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution :
    myAll (fun p => Nat.ble (twoProjArea01 p) 1) d4OriginTriangles = true ∧
    myAny (fun p => Nat.beq (twoProjArea01 p) 1) d4OriginTriangles = true :=
  ⟨rfl, rfl⟩
