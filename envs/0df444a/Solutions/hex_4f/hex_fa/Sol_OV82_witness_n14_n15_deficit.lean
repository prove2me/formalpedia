-- Prove2me | solution 1 for OV82.witness_n14_n15_deficit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:46:13.430249+00:00
-- url     : https://prove2.me/submissions/41bd84a1-9278-44dd-b2e0-38c1588d0057

import Mathlib
import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution :
    (let r14 := pascalRow 14
     let r15 := pascalRow 15
     checkRowMoment r14 0 [4, 5, 8, 9] &&
     checkRowMoment r14 1 [4, 5, 8, 9] &&
     checkRowMoment r15 0 [5, 6, 9, 10] &&
     checkRowMoment r15 1 [5, 6, 9, 10] &&
     checkRowMoment r15 2 [5, 6, 9, 10]) = true := by decide +kernel
