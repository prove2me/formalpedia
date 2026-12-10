-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.cert_torus_3x2_gauss_plaquette_commutation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:01:27.995524+00:00
-- url     : https://prove2.me/submissions/3bce9ab1-0351-4233-860a-c1686a816891

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution :
    (∀ vx : Fin 3, ∀ vy : Fin 2, ∀ px : Fin 3, ∀ py : Fin 2,
      parityBits 12 (torusStarMask 3 2 vx.val vy.val &&& torusPlaqMask 3 2 px.val py.val) = 0) ∧
    ((List.finRange 3).foldl (fun acc x =>
      (List.finRange 2).foldl (fun a y => a ^^^ torusStarMask 3 2 x.val y.val) acc) 0 = 0) ∧
    ((List.finRange 3).foldl (fun acc x =>
      (List.finRange 2).foldl (fun a y => a ^^^ torusPlaqMask 3 2 x.val y.val) acc) 0 = 0) := by
  decide
