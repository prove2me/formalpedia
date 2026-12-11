-- Prove2me | solution 2 for CommutatorMagic.householder_exact_disc_floor_2_over_2025
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:40:36.513359+00:00
-- url     : https://prove2.me/submissions/5ef2ca91-7c0d-4117-993a-f3479840835b

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    (16 : Int) * 9 - 142 = 2 ∧ 225 * 9 = 2025 := by
  decide
