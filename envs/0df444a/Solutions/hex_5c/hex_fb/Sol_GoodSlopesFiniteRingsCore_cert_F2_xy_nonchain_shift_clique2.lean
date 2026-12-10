-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.cert_F2_xy_nonchain_shift_clique2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:15:25.918035+00:00
-- url     : https://prove2.me/submissions/f1b4d87d-cbf6-4668-a823-731c95ec4d1e

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution :
    let gs := goodSlopeList 8 f2Eps3Add f2XYMul f2Eps3Shift
    gs.length == 4 &&
    (gs.filter (fun m => m / 4 == 0)).length == 2 &&
    (gs.filter (fun m => m / 4 == 1)).length == 2 &&
    verifyUnitClique gs [0, 5] f2Bit3UnitDiff 2 &&
    verifyUnitClique gs [2, 6] f2Bit3UnitDiff 2 = true := by
  decide
