-- Prove2me | solution 2 for CommutatorMagic.d6_crystal_kernel_three_real_roots
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:41:32.664817+00:00
-- url     : https://prove2.me/submissions/37410efc-afbc-44f9-a667-4e6964346561

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    let q : Int → Int := fun u => u * u * u - 90 * u * u + 150 * u - 8
    q 0 < 0 ∧ q 1 > 0 ∧ q 2 < 0 ∧ q 100 > 0 := by
  decide
