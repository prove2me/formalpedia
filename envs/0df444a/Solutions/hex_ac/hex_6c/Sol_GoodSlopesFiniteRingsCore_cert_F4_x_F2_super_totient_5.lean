-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.cert_F4_x_F2_super_totient_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:15:37.371809+00:00
-- url     : https://prove2.me/submissions/e5924d59-0b19-4606-969b-26f781d028e7

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution :
    (goodSlopeList 8 f2Eps3Add f4xF2Mul f4xF2CrossProj).length = 5 := by
  decide
