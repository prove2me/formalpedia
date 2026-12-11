-- Prove2me | solution 1 for Width3Beyond3Tenths.int_add_le_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:23:28.752792+00:00
-- url     : https://prove2.me/submissions/9f661de4-b25d-44ce-b609-d8dcdf07fc7e

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  omega
