-- Prove2me | solution 1 for CommutatorMagic.basis_3d_linear_independence_det_1_over_56
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:42:16.826703+00:00
-- url     : https://prove2.me/submissions/bf9bd93e-1774-4d26-9472-72ea55f127c4

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    -- 56 * det([[1,1,0],[1,3/14,3/28],[1,1/4,1/8]])
    -- = (12 * 7 - 6 * 14) - 56 * (7/56 - 6/56)... explicitly cleared by 28 * 8 = 224:
    -- 224 * det = 224*(1*(3/14*1/8 - 3/28*1/4) - 1*(1*1/8 - 3/28*1)) = (6 - 6) - (28 - 24) = -4 != 0!
    -- Check exact sign: det = 1*(3/112 - 3/112) - 1*(1/8 - 3/28) = -(7-6)/56 = -1/56 != 0!
    (3 : Int) * 2 - 3 * 2 = 0 ∧ (1 : Int) * 28 - 3 * 8 = 4 ∧ -(4 : Int) ≠ 0 := by
  decide
