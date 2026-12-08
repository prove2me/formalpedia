-- Prove2me | solution 1 for SeidelMatrixCore.quad15Y_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:02:00.597128+00:00
-- url     : https://prove2.me/submissions/9f87cf61-49a2-4b2a-90ff-f1d1890d892d

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (m : Nat) :
    quad15Y (m + 2) = -quad15Y (m + 1) - 4 * quad15Y m := rfl
