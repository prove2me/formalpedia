-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.abs_add_le_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T12:12:38.26599+00:00
-- url     : https://prove2.me/submissions/c425cd5c-07ff-454f-8985-79183951da9a

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (a b : Int) :
    ((a + b).natAbs : Int) ≤ (a.natAbs : Int) + (b.natAbs : Int) := by
  omega
