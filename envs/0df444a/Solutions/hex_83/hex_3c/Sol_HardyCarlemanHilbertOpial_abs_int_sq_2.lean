-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.abs_int_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T11:48:29.234901+00:00
-- url     : https://prove2.me/submissions/114081a9-2e56-4a72-bf46-ab853ea39199

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (x : Int) : ((x.natAbs : Int)) ^ 2 = x ^ 2 := by
  by_cases hx : 0 ≤ x
  · have h : (x.natAbs : Int) = x := by omega
    rw [h]
  · have h : (x.natAbs : Int) = -x := by omega
    rw [h]; grind
