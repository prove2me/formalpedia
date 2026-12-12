-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.abs_add_le_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:38:22.802392+00:00
-- url     : https://prove2.me/submissions/252dfc38-a804-418b-b200-5b1ba9bac44c

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (a b : Int) :
    ((a + b).natAbs : Int) ≤ (a.natAbs : Int) + (b.natAbs : Int) := by omega
