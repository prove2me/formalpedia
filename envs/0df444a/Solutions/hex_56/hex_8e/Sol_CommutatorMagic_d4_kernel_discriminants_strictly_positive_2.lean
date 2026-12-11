-- Prove2me | solution 2 for CommutatorMagic.d4_kernel_discriminants_strictly_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:41:04.569631+00:00
-- url     : https://prove2.me/submissions/76d897f8-977b-4445-b8e3-9ed38e99821a

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    (12 : Int) * 12 - 4 * 1 = 140 ∧
    (48 : Int) * 48 - 4 * 3 * 25 = 2004 ∧
    (8 : Int) * 8 * 5 - 4 * 2 = 312 := by
  decide
