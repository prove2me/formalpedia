-- Prove2me | solution 1 for CommutatorMagic.clifford_cl2_shatters_s4_wall
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:37:22.180988+00:00
-- url     : https://prove2.me/submissions/570ccba9-e0a3-4bcf-8b38-9cef5de8f589

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    (6 : Int) * 15 * 15 > 9 * 5 * 4 * 4 ∧
    (64 : Int) * 64 - 4 * 128 * 15 = -3584 := by
  decide
