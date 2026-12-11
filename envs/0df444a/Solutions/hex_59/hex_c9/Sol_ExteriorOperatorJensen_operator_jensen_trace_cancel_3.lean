-- Prove2me | solution 3 for ExteriorOperatorJensen.operator_jensen_trace_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:09:48.569833+00:00
-- url     : https://prove2.me/submissions/13008b14-a0b2-4db2-be85-7ebe2c2419d0

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (a L : Int) :
    L - (1 - a) * L = a * L := by
  rw [Int.sub_mul]
  omega
