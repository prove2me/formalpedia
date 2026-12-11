-- Prove2me | solution 2 for CommutatorMagic.non_integer_nu_half_cubic_discriminant_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:42:33.547894+00:00
-- url     : https://prove2.me/submissions/a86ce071-1efe-49eb-ad0d-c71a86144952

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    (72 : Int) * 72 * 90 * 90
    - 4 * 16 * 90 * 90 * 90
    - 4 * 72 * 72 * 72 * 35
    - 27 * 16 * 16 * 35 * 35
    + 18 * 16 * 72 * 90 * 35 = -69120 := by
  decide
