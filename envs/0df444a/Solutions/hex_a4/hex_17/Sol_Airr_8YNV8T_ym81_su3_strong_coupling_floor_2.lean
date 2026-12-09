-- Prove2me | solution 2 for Airr_8YNV8T.ym81_su3_strong_coupling_floor
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T07:07:50.14963+00:00
-- url     : https://prove2.me/submissions/e682b394-c8b6-4918-b1d9-b8a288e55d3f

import Definitions.hex_d2.hex_c7.Def_PolyakovSuscCerts_8YNV8T

open Airr_8YNV8T

theorem solution : ilt (SCALE / 9) (SCALE / 4) = true := by decide
