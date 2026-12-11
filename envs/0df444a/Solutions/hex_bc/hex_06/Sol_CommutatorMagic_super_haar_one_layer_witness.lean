-- Prove2me | solution 1 for CommutatorMagic.super_haar_one_layer_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:40:47.784844+00:00
-- url     : https://prove2.me/submissions/3934c8f7-7136-47d0-a22d-37f06b69525a

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    (3 : Int) * (5 - 1) * 25 = 12 * 5 * 5 ∧
    (12 : Int) * 225 * 4 = 27 * 25 * 16 ∧
    (27 : Int) * 10 < 81 * 4 ∧
    (81 : Int) * 16 < 135 * 10 ∧
    (135 : Int) < 9 * 16 ∧
    (16 : Int) * 9 - 12 * 9 = 4 * 9 := by
  decide
