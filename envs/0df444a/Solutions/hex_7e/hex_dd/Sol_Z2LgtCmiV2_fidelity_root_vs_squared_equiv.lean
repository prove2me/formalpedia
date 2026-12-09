-- Prove2me | solution 1 for Z2LgtCmiV2.fidelity_root_vs_squared_equiv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:08:16.693685+00:00
-- url     : https://prove2.me/submissions/67e6962a-264c-4a49-93e2-47c6bc0d19c8

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution
    (negLogF negLogFSq boundI : Int)
    (hConv : negLogFSq = 2 * negLogF) :
    boundI >= 2 * negLogF ↔ boundI >= negLogFSq := by
  rw [hConv]
