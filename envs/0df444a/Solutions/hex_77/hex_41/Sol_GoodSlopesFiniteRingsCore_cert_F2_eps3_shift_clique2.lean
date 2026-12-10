-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.cert_F2_eps3_shift_clique2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:15:09.118181+00:00
-- url     : https://prove2.me/submissions/851d4411-1c69-4bb3-be59-7548ca2dc949

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution :
    let gs := goodSlopeList 8 f2Eps3Add f2Eps3Mul f2Eps3Shift
    gs.length == 4 &&
    (gs.filter (fun m => m / 4 == 0)).length == 2 &&
    (gs.filter (fun m => m / 4 == 1)).length == 2 &&
    verifyUnitClique gs [0, 5] f2Bit3UnitDiff 2 = true := by
  decide
