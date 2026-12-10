-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.cert_F3_x_F3_super_totient_7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:15:54.099377+00:00
-- url     : https://prove2.me/submissions/95d1f25a-5829-4fc6-ba6e-f8125930d207

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution :
    (goodSlopeList 9 f3DualAdd f3xF3Mul f3DualSwap).length = 7 := by
  decide
